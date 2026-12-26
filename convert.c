/* 3GP -> MPEG-1 (256x144, 24 fps, MP2 32 kHz mono) using FFmpeg libraries */
#include <stdio.h>
#include <string.h>
#include <libavformat/avformat.h>
#include <libavcodec/avcodec.h>
#include <libswscale/swscale.h>
#include <libswresample/swresample.h>
#include <libavutil/audio_fifo.h>
#define OW 256
#define OH 144

static AVFormatContext *in, *out;
static AVCodecContext *vd, *ad, *ve, *ae;
static AVStream *vs, *as;
static AVFrame *fr, *vf, *af;
static AVPacket *pk, *opk;
static struct SwsContext *sws;
static SwrContext *swr;
static AVAudioFifo *fifo;
static long long vnext, anext;

static int write_out(AVCodecContext *c, AVStream *s, AVFrame *f) {
    if (avcodec_send_frame(c, f) < 0) return -1;
    while (!avcodec_receive_packet(c, opk)) {
        av_packet_rescale_ts(opk, c->time_base, s->time_base);
        opk->stream_index = s->index;
        if (av_interleaved_write_frame(out, opk) < 0) return -1;
    }
    return 0;
}

static AVCodecContext *open_dec(int type, int *idx) {
    const AVCodec *d = NULL;
    *idx = av_find_best_stream(in, type, -1, -1, &d, 0);
    if (*idx < 0 || !d) return NULL;
    AVCodecContext *c = avcodec_alloc_context3(d);
    avcodec_parameters_to_context(c, in->streams[*idx]->codecpar);
    c->thread_count = 1;
    if (avcodec_open2(c, d, NULL) < 0) avcodec_free_context(&c);
    return c;
}

static int video_frame(AVFrame *f, AVRational tb) {
    long long t = f->best_effort_timestamp;
    long long idx = t == AV_NOPTS_VALUE ? vnext : av_rescale_q(t, tb, ve->time_base);
    if (idx < vnext) return 0;              /* drop extra frames */
    /* keep the shape: fit inside 256x144, black bars around */
    int w = OW, h = f->height * OW / f->width;
    if (h > OH) { h = OH; w = f->width * OH / f->height; }
    w &= ~1; h &= ~1;
    int x = (OW - w) / 2 & ~1, y = (OH - h) / 2 & ~1;
    sws = sws_getCachedContext(sws, f->width, f->height, f->format, w, h, AV_PIX_FMT_YUV420P,
                               SWS_FAST_BILINEAR, NULL, NULL, NULL);
    if (!sws || av_frame_make_writable(vf) < 0) return -1;
    memset(vf->data[0], 16, vf->linesize[0] * OH);
    memset(vf->data[1], 128, vf->linesize[1] * OH / 2);
    memset(vf->data[2], 128, vf->linesize[2] * OH / 2);
    uint8_t *d[4] = { vf->data[0] + y * vf->linesize[0] + x,
                      vf->data[1] + y / 2 * vf->linesize[1] + x / 2,
                      vf->data[2] + y / 2 * vf->linesize[2] + x / 2 };
    sws_scale(sws, (const uint8_t *const *)f->data, f->linesize, 0, f->height, d, vf->linesize);
    while (vnext <= idx) {                  /* repeat to hold 24 fps */
        vf->pts = vnext++;
        if (write_out(ve, vs, vf)) return -1;
    }
    return 0;
}

static int audio_frame(AVFrame *f) {
    if (f) {
        int max = swr_get_out_samples(swr, f->nb_samples);
        uint8_t *buf = NULL;
        if (av_samples_alloc(&buf, NULL, 1, max, AV_SAMPLE_FMT_S16, 0) < 0) return -1;
        int n = swr_convert(swr, &buf, max, (const uint8_t **)f->extended_data, f->nb_samples);
        if (n > 0) av_audio_fifo_write(fifo, (void **)&buf, n);
        av_freep(&buf);
    }
    while (av_audio_fifo_size(fifo) >= ae->frame_size || (!f && av_audio_fifo_size(fifo) > 0)) {
        if (av_frame_make_writable(af) < 0) return -1;
        memset(af->data[0], 0, ae->frame_size * 2);
        av_audio_fifo_read(fifo, (void **)af->data, ae->frame_size);
        af->pts = anext;
        anext += ae->frame_size;
        if (write_out(ae, as, af)) return -1;
    }
    return 0;
}

static int decode(AVCodecContext *c, AVPacket *p, int video, AVRational tb) {
    if (avcodec_send_packet(c, p) < 0) return 0;   /* skip a bad packet */
    while (!avcodec_receive_frame(c, fr))
        if (video ? video_frame(fr, tb) : audio_frame(fr)) return -1;
    return 0;
}

static AVFrame *new_video_frame(void) {
    AVFrame *f = av_frame_alloc();
    f->format = AV_PIX_FMT_YUV420P; f->width = OW; f->height = OH;
    av_frame_get_buffer(f, 0);
    return f;
}

/* returns NULL on success, or what went wrong. tick() returns 1 to cancel */
const char *convert_3gp(const char *src, const char *dst, int (*tick)(int percent)) {
    const char *err = "Cannot read that file";
    char a[600], b[600];
    int vi = -1, ai = -1, last = -1;
    in = out = NULL; vd = ad = ve = ae = NULL; vs = as = NULL;
    sws = NULL; swr = NULL; fifo = NULL; vf = af = NULL;
    vnext = anext = 0;
    fr = av_frame_alloc(); pk = av_packet_alloc(); opk = av_packet_alloc();
    snprintf(a, sizeof(a), "file:%s", src);    /* or "mass:" looks like a protocol */
    snprintf(b, sizeof(b), "file:%s", dst);
    if (avformat_open_input(&in, a, NULL, NULL) < 0 || avformat_find_stream_info(in, NULL) < 0) goto end;
    vd = open_dec(AVMEDIA_TYPE_VIDEO, &vi);
    ad = open_dec(AVMEDIA_TYPE_AUDIO, &ai);
    err = "Video format not supported";
    if (!vd) goto end;
    err = "Cannot start the encoder";
    if (avformat_alloc_output_context2(&out, NULL, "mpeg", b) < 0) goto end;
    const AVCodec *c = avcodec_find_encoder(AV_CODEC_ID_MPEG1VIDEO);
    if (!c) goto end;
    ve = avcodec_alloc_context3(c);
    ve->width = OW; ve->height = OH; ve->pix_fmt = AV_PIX_FMT_YUV420P;
    ve->time_base = (AVRational){1, 24}; ve->framerate = (AVRational){24, 1};
    ve->bit_rate = 600000; ve->gop_size = 12; ve->max_b_frames = 0; ve->thread_count = 1;
    if (avcodec_open2(ve, c, NULL) < 0) goto end;
    vs = avformat_new_stream(out, NULL);
    avcodec_parameters_from_context(vs->codecpar, ve);
    vf = new_video_frame();
    if (ad) {
        AVChannelLayout mono = AV_CHANNEL_LAYOUT_MONO;
        c = avcodec_find_encoder(AV_CODEC_ID_MP2);
        if (!c) goto end;
        ae = avcodec_alloc_context3(c);
        ae->sample_rate = 32000; ae->sample_fmt = AV_SAMPLE_FMT_S16; ae->bit_rate = 64000;
        ae->time_base = (AVRational){1, 32000}; ae->ch_layout = mono;
        if (avcodec_open2(ae, c, NULL) < 0) goto end;
        as = avformat_new_stream(out, NULL);
        avcodec_parameters_from_context(as->codecpar, ae);
        if (swr_alloc_set_opts2(&swr, &mono, AV_SAMPLE_FMT_S16, 32000, &ad->ch_layout,
                                ad->sample_fmt, ad->sample_rate, 0, NULL) < 0 || swr_init(swr) < 0) goto end;
        fifo = av_audio_fifo_alloc(AV_SAMPLE_FMT_S16, 1, ae->frame_size * 4);
        af = av_frame_alloc();
        af->format = AV_SAMPLE_FMT_S16; af->nb_samples = ae->frame_size;
        af->sample_rate = 32000; af->ch_layout = mono;
        av_frame_get_buffer(af, 0);
    }
    err = "Cannot write to the USB drive";
    if (avio_open(&out->pb, b, AVIO_FLAG_WRITE) < 0 || avformat_write_header(out, NULL) < 0) goto end;
    while (av_read_frame(in, pk) >= 0) {
        int r = 0;
        if (pk->stream_index == vi) {
            long long total = in->duration > 0 ? in->duration * 24 / AV_TIME_BASE : 0;
            int pc = total ? (int)(vnext * 100 / total) : 0;
            if (pc > 100) pc = 100;
            if (tick(pc != last ? (last = pc) : -1)) { err = "Cancelled"; av_packet_unref(pk); goto end; }
            r = decode(vd, pk, 1, in->streams[vi]->time_base);
        } else if (ad && pk->stream_index == ai) r = decode(ad, pk, 0, (AVRational){1, 1});
        av_packet_unref(pk);
        if (r) goto end;
    }
    if (decode(vd, NULL, 1, in->streams[vi]->time_base) || write_out(ve, vs, NULL)) goto end;
    if (ad && (decode(ad, NULL, 0, (AVRational){1, 1}) || audio_frame(NULL) || write_out(ae, as, NULL))) goto end;
    if (!vnext || av_write_trailer(out) < 0) goto end;
    err = NULL;
end:
    if (out) { if (out->pb) avio_closep(&out->pb); avformat_free_context(out); }
    avformat_close_input(&in);
    avcodec_free_context(&vd); avcodec_free_context(&ad);
    avcodec_free_context(&ve); avcodec_free_context(&ae);
    av_frame_free(&fr); av_frame_free(&vf); av_frame_free(&af);
    av_packet_free(&pk); av_packet_free(&opk);
    sws_freeContext(sws); swr_free(&swr);
    if (fifo) av_audio_fifo_free(fifo);
    if (err) remove(dst);
    return err;
}

/* 32-bit atomics that the PS2 toolchain lacks. Nothing here runs FFmpeg in
   more than one thread (built with --disable-pthreads), so plain code is enough. */
#define ATOM(name) __asm__("__atomic_" name "_4")
typedef unsigned int u4;
u4 at_load(const volatile void *p, int m) ATOM("load");
void at_store(volatile void *p, u4 v, int m) ATOM("store");
u4 at_xchg(volatile void *p, u4 v, int m) ATOM("exchange");
_Bool at_cas(volatile void *p, void *e, u4 v, int s, int f) ATOM("compare_exchange");
u4 at_add(volatile void *p, u4 v, int m) ATOM("fetch_add");
u4 at_sub(volatile void *p, u4 v, int m) ATOM("fetch_sub");
u4 at_or(volatile void *p, u4 v, int m) ATOM("fetch_or");
u4 at_and(volatile void *p, u4 v, int m) ATOM("fetch_and");

u4 at_load(const volatile void *p, int m) { return *(const volatile u4 *)p; }
void at_store(volatile void *p, u4 v, int m) { *(volatile u4 *)p = v; }
u4 at_xchg(volatile void *p, u4 v, int m) { u4 o = *(volatile u4 *)p; *(volatile u4 *)p = v; return o; }
_Bool at_cas(volatile void *p, void *e, u4 v, int s, int f) {
    if (*(volatile u4 *)p == *(u4 *)e) { *(volatile u4 *)p = v; return 1; }
    *(u4 *)e = *(volatile u4 *)p;
    return 0;
}
u4 at_add(volatile void *p, u4 v, int m) { u4 o = *(volatile u4 *)p; *(volatile u4 *)p = o + v; return o; }
u4 at_sub(volatile void *p, u4 v, int m) { u4 o = *(volatile u4 *)p; *(volatile u4 *)p = o - v; return o; }
u4 at_or(volatile void *p, u4 v, int m) { u4 o = *(volatile u4 *)p; *(volatile u4 *)p = o | v; return o; }
u4 at_and(volatile void *p, u4 v, int m) { u4 o = *(volatile u4 *)p; *(volatile u4 *)p = o & v; return o; }
