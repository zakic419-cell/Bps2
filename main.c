#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <ctype.h>
#include <unistd.h>
#include <kernel.h>
#include <sifrpc.h>
#include <iopcontrol.h>
#include <loadfile.h>
#include <sbv_patches.h>
#include <debug.h>
#include <libkbd.h>
#include <netman.h>
#include <ps2ip.h>
#include <netdb.h>
#include <dma.h>
#include <graph.h>
#include <gs_psm.h>   /* GS_PSM_32 */
#include <libpad.h>
#include <stdarg.h>
#include "font8x8_basic.h"
#include "duktape.h"
#include <audsrv.h>
#define STB_IMAGE_IMPLEMENTATION
#define STBI_NO_STDIO
#define STBI_MAX_DIMENSIONS 2048
#define STBI_NO_HDR
#define STBI_NO_LINEAR
#define STBI_NO_THREAD_LOCALS
#include "stb_image.h"
#include "webp/decode.h"
#include <wolfssl/options.h>
#include <wolfssl/ssl.h>

#define MINIMP3_NO_SIMD
#define MINIMP3_IMPLEMENTATION
#include "minimp3.h"
#define DR_WAV_NO_STDIO
#define DR_WAV_IMPLEMENTATION
#include "dr_wav.h"
#define DR_FLAC_NO_STDIO
#define DR_FLAC_IMPLEMENTATION
#include "dr_flac.h"
#define STB_VORBIS_NO_STDIO
#define STB_VORBIS_NO_PUSHDATA_API
#define get_bits vorbis_get_bits   /* minimp3 has its own get_bits */
#include "stb_vorbis.c"
#undef get_bits
#undef L
#undef C
#undef R
#undef LOAD
#define IRX(n) extern unsigned char n[]; extern unsigned int size_##n;
IRX(dev9_irx) IRX(netman_irx) IRX(smap_irx) IRX(usbd_irx) IRX(kbd_irx) IRX(audsrv_irx) IRX(iomanx_irx) IRX(filexio_irx) IRX(bdm_irx) IRX(fatfs_irx) IRX(usbmass_irx)
#define LOAD(n) SifExecModuleBuffer(n, size_##n, 0, NULL, NULL)

#define PAGE_MAX (4*1024*1024)
#define LINKS 1500
#define URL 512
static char page[PAGE_MAX + 1], links[LINKS][URL], cur[URL], hist[16][URL];
static int nlinks, nhist;
static int opt_js = 1, opt_img = 1, opt_cookie = 1;   /* settings (F3 or START) */
static int internal;   /* set only while drawing our own settings page */
static int blen;
static int stop_loading = 0;
static u64 pkt[12 + 640 * 64 / 2] __attribute__((aligned(64)));

/* Dynamic image list (no fixed 8-image limit) */
static char (*imgs)[URL] = NULL;
static int nimgs = 0, imgs_cap = 0;

/* Dynamic external script queue */
static char (*ext_scripts)[URL] = NULL;
static int nscripts = 0, scripts_cap = 0;

/* case-insensitive strstr */
static char *findi(char *s, const char *find) {
    size_t n = strlen(find);
    for (; *s; s++)
        if (!strncasecmp(s, find, n)) return s;
    return NULL;
}

/* ---- GUI: draw into fb[], then copy it to the screen ---- */
#define W 640
#define H 448
#define TOP 48
#define BOT 416
#define WIDTH 592
#define ITEMS 16000
#define TEXT  (256*1024)
#define IW 160
#define IH 16    /* small placeholder until the picture arrives */
#define IMG_RAM (6 * 1024 * 1024)

#define WHITE 0xFFFFFF
#define BLACK 0x000000
#define GREY  0xD8D8D8
#define LINKC 0x990000
#define BOLDC 0x000000
#define HEADC 0x202020

typedef struct { short x, link, img, scale; int y, text; u32 color; } Item;
static Item items[ITEMS];
static char text[TEXT];
static int nitems, ntext, scroll, px = 320, py = 224, editing;
static char addr[URL], msg[80];
static char formq[URL];      /* set while typing in a page's search box */
static u32 fb[W * H];
static u32 **thumbs = NULL;
static int thumbs_cap = 0;

static void clear_media(void) {
    if (thumbs) {
        for (int i = 0; i < thumbs_cap; i++) {
            if (thumbs[i]) free(thumbs[i]);
        }
        free(thumbs);
        thumbs = NULL;
        thumbs_cap = 0;
    }
    if (imgs) {
        free(imgs);
        imgs = NULL;
        imgs_cap = 0;
    }
    nimgs = 0;
    if (ext_scripts) {
        free(ext_scripts);
        ext_scripts = NULL;
        scripts_cap = 0;
    }
    nscripts = 0;
}

static int add_image_slot(const char *url) {
    if (nimgs >= 200) return 0;
    if (nimgs >= imgs_cap) {
        int new_cap = imgs_cap ? imgs_cap * 2 : 16;
        char (*new_imgs)[URL] = realloc(imgs, new_cap * sizeof(*imgs));
        if (!new_imgs) return 0;
        imgs = new_imgs;
        imgs_cap = new_cap;
    }
    if (nimgs >= thumbs_cap) {
        int new_cap = thumbs_cap ? thumbs_cap * 2 : 16;
        u32 **new_thumbs = realloc(thumbs, new_cap * sizeof(*thumbs));
        if (!new_thumbs) return 0;
        for (int i = thumbs_cap; i < new_cap; i++) new_thumbs[i] = NULL;
        thumbs = new_thumbs;
        thumbs_cap = new_cap;
    }
    u32 *buf = malloc((IW * IH + 2) * sizeof(u32));
    if (!buf) return 0;
    memset(buf, 0xEE, (IW * IH + 2) * sizeof(u32));
    buf[0] = IW; buf[1] = IH;
    thumbs[nimgs] = buf;
    snprintf(imgs[nimgs], URL, "%s", url);
    nimgs++;
    return nimgs;
}

static void add_script_url(const char *url) {
    if (nscripts >= scripts_cap) {
        int new_cap = scripts_cap ? scripts_cap * 2 : 16;
        char (*new_scripts)[URL] = realloc(ext_scripts, new_cap * sizeof(*ext_scripts));
        if (!new_scripts) return;
        ext_scripts = new_scripts;
        scripts_cap = new_cap;
    }
    snprintf(ext_scripts[nscripts], URL, "%s", url);
    nscripts++;
}

static void rect(int x, int y, int w, int h, u32 c) {
    for (int j = y < 0 ? 0 : y; j < y + h && j < H; j++)
        for (int i = x < 0 ? 0 : x; i < x + w && i < W; i++) fb[j * W + i] = c;
}

/* clip0..clip1 keeps page text out of the toolbar */
static void draw(int x, int y, const char *s, u32 c, int sc, int clip0, int clip1) {
    for (; *s; s++, x += 8 * sc)
        for (int j = 0; j < 12 * sc; j++) {
            if (y + j < clip0 || y + j >= clip1) continue;
            int bits = font8x8_basic[*s & 127][j * 2 / (3 * sc)];
            for (int i = 0; i < 8 * sc; i++)
                if ((bits >> (i / sc) & 1) && x + i >= 0 && x + i < W) fb[(y + j) * W + x + i] = c;
        }
}

static void paint(void) {
    rect(0, 0, W, H, WHITE);
    for (int n = 0; n < nitems; n++) {
        Item *it = &items[n];
        int y = TOP + it->y - scroll;
        int tall = 32;
        if (it->img && thumbs && thumbs[it->img - 1]) tall = thumbs[it->img - 1][1];
        if (y >= BOT || y + tall < TOP) continue;
        if (it->img) {
            int idx = it->img - 1;
            if (thumbs && idx >= 0 && idx < thumbs_cap && thumbs[idx]) {
                int iw = thumbs[idx][0], ih = thumbs[idx][1];
                if (iw > W - 24 - it->x) iw = W - 24 - it->x;
                for (int j = 0; j < ih; j++)
                    if (y + j >= TOP && y + j < BOT)
                        memcpy(&fb[(y + j) * W + 24 + it->x], &thumbs[idx][2 + j * thumbs[idx][0]], iw * 4);
            }
            continue;
        }
        const char *s = text + it->text;
        if (it->link && !strncmp(links[it->link - 1], "form:", 5)) {
            int bw = 8 * strlen(s), button = !strcmp(s, " Search ");
            if (y - 3 >= TOP && y + 15 < BOT) {
                rect(22 + it->x, y - 3, bw + 4, 18, 0x606060);
                rect(24 + it->x, y - 1, bw, 14, button ? 0x404040 : WHITE);
            }
            char typing[40];
            if (!button && editing && !strcmp(formq, links[it->link - 1] + 5)) {
                int len = strlen(addr);   /* show the end of long text */
                snprintf(typing, sizeof(typing), " %s_", addr + (len > 32 ? len - 32 : 0));
                s = typing;
                rect(24 + it->x, y - 1, bw, 14, WHITE);
            }
            draw(24 + it->x, y, s, button ? WHITE : s == typing ? BLACK : 0x606060, 1, TOP, BOT);
            continue;
        }
        draw(24 + it->x, y, s, it->color, it->scale, TOP, BOT);
        if (it->link && y + 11 >= TOP && y + 11 < BOT) rect(24 + it->x, y + 11, 8 * strlen(s), 1, it->color);
    }
    /* toolbar */
    rect(0, 0, W, TOP - 4, GREY);
    rect(24, 16, 48, 22, WHITE);
    draw(32, 19, "<--", nhist ? BLACK : 0x909090, 1, 0, H);
    /* search box with a border, plus a button */
    rect(78, 14, 484, 26, editing ? LINKC : 0x808080);
    rect(80, 16, 480, 22, WHITE);
    rect(566, 14, 50, 26, LINKC);
    draw(575, 19, "GO", WHITE, 2 / 2, 0, H);
    const char *a = editing ? addr : cur[0] ? cur : "Search or type URL";
    int len = strlen(a);
    char shown[60];
    snprintf(shown, sizeof(shown), "%.57s%s", editing && len > 57 ? a + len - 57 : a, editing ? "_" : "");
    draw(88, 19, shown, BLACK, 1, 0, H);
    rect(0, BOT, W, H - BOT, GREY);
    draw(24, BOT + 1, msg, BLACK, 1, 0, H);
}

static void present(void) {
    u32 under[12 * 12];
    paint();
    if (px > W - 12) px = W - 12;
    if (py > H - 12) py = H - 12;
    for (int j = 0; j < 12; j++)
        for (int i = 0; i < 12; i++) {
            under[j * 12 + i] = fb[(py + j) * W + px + i];
            if (i <= j && i + j < 16) fb[(py + j) * W + px + i] = (i == 0 || i == j || i + j == 15) ? 0xFFFFFF : 0x000000;
        }
    for (int y = 0; y < H; y += 64) {
        int qwc = W * 64 / 4;
        pkt[0] = 4 | (1ULL << 60); pkt[1] = 0xE;
        pkt[2] = 10ULL << 48; pkt[3] = 0x50;
        pkt[4] = (u64)y << 48; pkt[5] = 0x51;
        pkt[6] = W | (64ULL << 32); pkt[7] = 0x52;
        pkt[8] = 0; pkt[9] = 0x53;
        pkt[10] = qwc | (1ULL << 15) | (2ULL << 58); pkt[11] = 0;
        memcpy(&pkt[12], &fb[y * W], W * 64 * 4);
        FlushCache(0);
        dma_channel_send_normal(DMA_CHANNEL_GIF, pkt, 6 + qwc, 0, 0);
        dma_channel_wait(DMA_CHANNEL_GIF, 0);
    }
    for (int j = 0; j < 12; j++) memcpy(&fb[(py + j) * W + px], &under[j * 12], 48);
}

static void status(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(msg, 74, fmt, ap);
    va_end(ap);
    present();
}

static int check_stop(void) {
    kbd_rawkey k;
    while (PS2KbdReadRaw(&k) > 0) {
        if (k.state == PS2KBD_RAWKEY_DOWN && k.key == 0x42) { /* F9: Stop */
            stop_loading = 1;
            return 1;
        }
    }
    return stop_loading;
}

/* ---- page layout ---- */
static int col, docy, lineh = 14;

static Item *add(void) {
    if (nitems == ITEMS) return NULL;
    Item *it = &items[nitems++];
    memset(it, 0, sizeof(*it));
    it->x = col;
    it->y = docy;
    return it;
}

static int center, linestart;

static void newline(void) {
    if (linestart > nitems) linestart = 0;
    if (center && col && col < WIDTH)
        for (int i = linestart; i < nitems; i++) items[i].x += (WIDTH - col) / 2;
    linestart = nitems;
    docy += lineh;
    lineh = 14;
    col = 0;
}

static WOLFSSL_CTX *ctx;

static int net_recv(WOLFSSL *ssl, char *buf, int sz, void *c) {
    int n = recv(*(int *)c, buf, sz, 0);
    (void)ssl;
    return n > 0 ? n : n == 0 ? WOLFSSL_CBIO_ERR_CONN_CLOSE : WOLFSSL_CBIO_ERR_GENERAL;
}

static int net_send(WOLFSSL *ssl, char *buf, int sz, void *c) {
    int n = send(*(int *)c, buf, sz, 0);
    (void)ssl;
    return n > 0 ? n : WOLFSSL_CBIO_ERR_GENERAL;
}

static void join(const char *h, char *out) {
    char host[URL], *p;
    if (!strncmp(h, "http://", 7) || !strncmp(h, "https://", 8)) { snprintf(out, URL, "%s", h); return; }
    if (!strncmp(h, "//", 2)) { snprintf(out, URL, "%.*s%s", (int)strcspn(cur, "/"), cur, h); return; }
    if (h[0] == '?' || !h[0]) { snprintf(out, URL, "%.*s%.300s", (int)strcspn(cur, "?"), cur, h); return; }
    snprintf(host, URL, "%s", cur);
    host[strcspn(host, "?")] = 0;
    int skip = !strncmp(host, "https://", 8) ? 8 : 7;
    p = strchr(host + skip, '/');
    if (h[0] == '/') { if (p) *p = 0; snprintf(out, URL, "%.200s%.300s", host, h); return; }
    p = strrchr(host + skip, '/');
    if (p) *p = 0;
    snprintf(out, URL, "%.200s/%.300s", host, h);
}

/* remove /./ and /../ from the path, and encode spaces */
static void tidy(char *u) {
    char *p = strstr(u, "://");
    if (p && (p = strchr(p + 3, '/'))) {
        char *r = p, *w = p;
        while (*r && *r != '?') {
            if (!strncmp(r, "/./", 3)) { r += 2; continue; }
            if (!strncmp(r, "/../", 4)) { r += 3; while (w > p && *--w != '/'); continue; }
            *w++ = *r++;
        }
        memmove(w, r, strlen(r) + 1);
    }
    char t[URL];
    int n = 0;
    for (const char *q = u; *q && n < URL - 4; q++) {
        if (*q == ' ') { memcpy(t + n, "%20", 3); n += 3; }
        else if ((unsigned char)*q > ' ') t[n++] = *q;
    }
    t[n] = 0;
    strcpy(u, t);
}

static void resolve(const char *h, char *out) {
    join(h, out);
    tidy(out);
}

/* ---- HTML ---- */

static int gap, blank, color = BLACK;

/* put text on the line; gap means there was white space before it */
static char formact[URL];   /* where the current <form> sends */

static void word(const char *w) {
    int n = strlen(w), sc = color == HEADC ? 2 : 1, sp;
    if (!n) return;
    sp = gap && col ? 8 * sc : 0;
    if (col && col + 8 * sc * n + sp > WIDTH) { newline(); sp = 0; }
    col += sp;
    Item *it = ntext + n + 1 <= TEXT ? add() : NULL;
    if (it) {
        it->text = ntext;
        it->color = color;
        it->scale = sc;
        it->link = color == LINKC ? nlinks : 0;
        memcpy(text + ntext, w, n + 1);
        ntext += n + 1;
    }
    col += 8 * sc * n;
    if (12 * sc + 2 > lineh) lineh = 12 * sc + 2;
    gap = blank = 0;
}

/* end the line, and with space set also leave one empty line */
static void endline(int space) {
    if (col) newline();
    if (space && !blank) { newline(); blank = 1; }
    gap = 0;
}

/* ---- cookies: kept in RAM until the PS2 is switched off ---- */
#define COOKIES 64
static struct { char dom[128], path[128], name[64], val[512]; int hostonly, secure, httponly; } jar[COOKIES];
static int jarnext;

static void url_parts(const char *url, char *host, int max, const char **path) {
    const char *p = strstr(url, "://");
    p = p ? p + 3 : url;
    int n = strcspn(p, "/?:");
    snprintf(host, max, "%.*s", n, p);
    const char *s = strchr(p, '/');
    *path = s ? s : "/";
}

static int domain_ok(const char *host, const char *dom) {
    int h = strlen(host), d = strlen(dom);
    return h >= d && !strcasecmp(host + h - d, dom) && (h == d || host[h - d - 1] == '.');
}

/* line is "name=value; Domain=...; Path=...", from a server or from a script */
static void set_cookie(const char *line, const char *url, int script) {
    char host[128], dom[128], path[128] = "/", name[64], val[512];
    const char *unused;
    url_parts(url, host, sizeof(host), &unused);
    snprintf(dom, sizeof(dom), "%s", host);
    int hostonly = 1, secure = 0, httponly = 0, gone = 0;
    if (!opt_cookie) return;
    while (*line == ' ') line++;
    int len = strcspn(line, ";"), eq = strcspn(line, "=;");
    if (!eq || eq >= len || eq >= (int)sizeof(name) || len - eq > (int)sizeof(val)) return;
    snprintf(name, sizeof(name), "%.*s", eq, line);
    snprintf(val, sizeof(val), "%.*s", len - eq - 1, line + eq + 1);
    for (const char *a = line + len; *a; a += strcspn(a, ";")) {
        while (*a == ';' || *a == ' ') a++;
        int al = strcspn(a, ";");
        if (!strncasecmp(a, "domain=", 7)) {
            const char *d = a + 7 + (a[7] == '.');
            char want[128];
            snprintf(want, sizeof(want), "%.*s", (int)strcspn(d, "; "), d);
            if (!strchr(want, '.') || !domain_ok(host, want)) return;   /* not this site's to set */
            strcpy(dom, want);
            hostonly = 0;
        } else if (!strncasecmp(a, "path=/", 6)) snprintf(path, sizeof(path), "%.*s", al - 5, a + 5);
        else if (!strncasecmp(a, "secure", 6)) secure = 1;
        else if (!strncasecmp(a, "httponly", 8)) httponly = !script;
        else if (!strncasecmp(a, "max-age=", 8)) gone |= atoi(a + 8) <= 0;
        else if (!strncasecmp(a, "expires=", 8)) {
            char when[48];   /* no clock to rely on: 1970 means "delete" */
            snprintf(when, sizeof(when), "%.*s", al - 8, a + 8);
            gone |= strstr(when, "1970") != NULL;
        }
    }
    int k = -1;
    for (int i = 0; i < COOKIES; i++)
        if (jar[i].name[0] && !strcmp(jar[i].name, name) && !strcasecmp(jar[i].dom, dom) && !strcmp(jar[i].path, path)) k = i;
    if (k >= 0 && script && jar[k].httponly) return;
    if (gone) { if (k >= 0) jar[k].name[0] = 0; return; }
    for (int i = 0; k < 0 && i < COOKIES; i++) if (!jar[i].name[0]) k = i;
    if (k < 0) k = jarnext++ % COOKIES;
    strcpy(jar[k].dom, dom); strcpy(jar[k].path, path); strcpy(jar[k].name, name); strcpy(jar[k].val, val);
    jar[k].hostonly = hostonly; jar[k].secure = secure; jar[k].httponly = httponly;
}

/* "a=1; b=2" for this address */
static void get_cookies(const char *url, char *out, int max, int script) {
    char host[128];
    const char *path;
    url_parts(url, host, sizeof(host), &path);
    int n = 0, tls = !strncmp(url, "https://", 8);
    out[0] = 0;
    for (int i = 0; opt_cookie && i < COOKIES; i++) {
        if (!jar[i].name[0] || (jar[i].secure && !tls) || (script && jar[i].httponly)) continue;
        if (jar[i].hostonly ? strcasecmp(host, jar[i].dom) : !domain_ok(host, jar[i].dom)) continue;
        int pl = strlen(jar[i].path);
        if (strncmp(path, jar[i].path, pl) || (jar[i].path[pl - 1] != '/' && path[pl] && path[pl] != '/' && path[pl] != '?')) continue;
        int need = strlen(jar[i].name) + strlen(jar[i].val) + 3;
        if (n + need < max) n += snprintf(out + n, max - n, "%s%s=%s", n ? "; " : "", jar[i].name, jar[i].val);
    }
}

/* ---- JavaScript (Duktape) ---- */
static duk_context *js_ctx = NULL;

static duk_ret_t js_alert(duk_context *dc) {
    const char *s = duk_safe_to_string(dc, 0);
    status("JS: %s", s);
    return 0;
}

static duk_ret_t js_console_log(duk_context *dc) {
    int n = duk_get_top(dc);
    char buf[80];
    buf[0] = 0;
    for (int i = 0; i < n; i++) {
        size_t len = strlen(buf);
        snprintf(buf + len, sizeof(buf) - len, "%s%s", i ? " " : "", duk_safe_to_string(dc, i));
    }
    status("LOG: %s", buf);
    return 0;
}

static duk_ret_t js_doc_write(duk_context *dc) {
    int n = duk_get_top(dc);
    char w[72];
    for (int i = 0; i < n; i++) {
        const char *s = duk_safe_to_string(dc, i);
        int k = 0;
        color = BLACK;
        for (; *s; s++) {
            if (*s == '\n') {
                w[k] = 0; word(w); k = 0;
                endline(0);
            } else if (isspace((unsigned char)*s)) {
                w[k] = 0; word(w); k = 0;
                gap = 1;
            } else {
                w[k++] = *s;
                if (k == 70) { w[k] = 0; word(w); k = 0; }
            }
        }
        if (k) { w[k] = 0; word(w); }
    }
    return 0;
}

#define JS_RAM (4 * 1024 * 1024)
static size_t js_used;

static void *js_alloc(void *u, duk_size_t n) {
    (void)u;
    if (!n || n > JS_RAM || js_used + n > JS_RAM) return NULL;
    char *p = malloc(n + 16);
    if (!p) return NULL;
    *(size_t *)p = n;
    js_used += n;
    return p + 16;
}

static void js_free(void *u, void *ptr) {
    (void)u;
    if (!ptr) return;
    char *p = (char *)ptr - 16;
    js_used -= *(size_t *)p;
    free(p);
}

static void *js_realloc(void *u, void *ptr, duk_size_t n) {
    if (!ptr) return js_alloc(u, n);
    if (!n) { js_free(u, ptr); return NULL; }
    size_t old = *(size_t *)((char *)ptr - 16);
    void *q = js_alloc(u, n);
    if (!q) return NULL;
    memcpy(q, ptr, old < n ? old : n);
    js_free(u, ptr);
    return q;
}

static duk_ret_t js_get_cookie(duk_context *dc) {
    char all[1500];
    get_cookies(cur, all, sizeof(all), 1);
    duk_push_string(dc, all);
    return 1;
}

static duk_ret_t js_set_cookie(duk_context *dc) {
    set_cookie(duk_safe_to_string(dc, 0), cur, 1);
    return 0;
}

static void js_reset(void) {
    if (js_ctx) {
        duk_destroy_heap(js_ctx);
        js_ctx = NULL;
    }
    js_ctx = duk_create_heap(js_alloc, js_realloc, js_free, NULL, NULL);
    if (!js_ctx) return;

    /* alert() */
    duk_push_c_function(js_ctx, js_alert, 1);
    duk_put_global_string(js_ctx, "alert");

    /* console.log() */
    duk_push_object(js_ctx);
    duk_push_c_function(js_ctx, js_console_log, DUK_VARARGS);
    duk_put_prop_string(js_ctx, -2, "log");
    duk_put_global_string(js_ctx, "console");

    /* document.write() / document.writeln() */
    duk_push_object(js_ctx);
    duk_push_c_function(js_ctx, js_doc_write, DUK_VARARGS);
    duk_put_prop_string(js_ctx, -2, "write");
    duk_push_c_function(js_ctx, js_doc_write, DUK_VARARGS);
    duk_put_prop_string(js_ctx, -2, "writeln");
    duk_push_string(js_ctx, "cookie");
    duk_push_c_function(js_ctx, js_get_cookie, 0);
    duk_push_c_function(js_ctx, js_set_cookie, 1);
    duk_def_prop(js_ctx, -4, DUK_DEFPROP_HAVE_GETTER | DUK_DEFPROP_HAVE_SETTER);
    duk_put_global_string(js_ctx, "document");

    /* window -> global */
    duk_push_global_object(js_ctx);
    duk_put_global_string(js_ctx, "window");
}

static void js_eval(const char *code) {
    if (!opt_js || !js_ctx || !code || !code[0]) return;
    if (duk_peval_string(js_ctx, code) != 0) {
        /* ignore minor script errors so the page continues rendering */
    }
    duk_pop(js_ctx);
}

/* one character (entity or UTF-8) as a number; moves *s past it */
static unsigned decode(const char **s) {
    static const struct { const char *name; unsigned cp; } ent[] = {
        {"amp", '&'}, {"lt", '<'}, {"gt", '>'}, {"quot", '"'}, {"apos", '\''}, {"nbsp", ' '},
        {"ndash", 0x2013}, {"mdash", 0x2014}, {"lsquo", 0x2018}, {"rsquo", 0x2019},
        {"ldquo", 0x201C}, {"rdquo", 0x201D}, {"hellip", 0x2026}, {"bull", 0x2022},
        {"middot", 0xB7}, {"copy", 0xA9}, {"reg", 0xAE}, {"times", 0xD7}
    };
    const unsigned char *p = (const unsigned char *)*s;
    unsigned cp = *p++;
    if (cp == '&') {
        const char *q = (const char *)p;
        if (*q == '#') {
            int hex = (q[1] | 32) == 'x';
            char *end;
            unsigned long v = strtoul(q + 1 + hex, &end, hex ? 16 : 10);
            if (end != q + 1 + hex) { *s = end + (*end == ';'); return v; }
        }
        for (unsigned i = 0; i < sizeof(ent) / sizeof(ent[0]); i++) {
            size_t n = strlen(ent[i].name);
            if (!strncmp(q, ent[i].name, n) && q[n] == ';') { *s = q + n + 1; return ent[i].cp; }
        }
    } else if (cp >= 0xC2 && cp <= 0xF4) {
        int more = cp >= 0xF0 ? 3 : cp >= 0xE0 ? 2 : 1, i = 0;
        unsigned v = cp & (0x3F >> more);
        while (i < more && (p[i] & 0xC0) == 0x80) v = (v << 6) | (p[i++] & 0x3F);
        if (i == more) { cp = v; p += more; }
    }
    *s = (const char *)p;
    return cp;
}

/* the screen font is ASCII: find the closest thing */
static const char *ascii(unsigned cp) {
    static const char latin[] = "AAAAAAACEEEEIIIIDNOOOOOxOUUUUYPsaaaaaaaceeeeiiiidnooooo/ouuuuypy";
    static char one[2];
    if (cp == 0x2018 || cp == 0x2019) return "'";
    if (cp == 0x201C || cp == 0x201D) return "\"";
    if (cp == 0x2013) return "-";
    if (cp == 0x2014) return "--";
    if (cp == 0x2026) return "...";
    if (cp == 0x2022 || cp == 0xB7) return "*";
    if (cp == 0xA9) return "(c)";
    if (cp == 0xAE) return "(R)";
    if (cp == 0x20AC) return "EUR";
    if (cp == 0xA3) return "GBP";
    if (cp == 0xD7) return "x";
    one[0] = cp >= 0xC0 && cp <= 0xFF ? latin[cp - 0xC0] : cp >= 32 && cp < 127 ? cp : 0;
    return one;
}

/* value of attribute name inside a tag; returns 0 if it is not there */
static int attr(const char *t, const char *name, char *out, int max) {
    while (*t && !isspace((unsigned char)*t)) t++;
    while (*t) {
        while (isspace((unsigned char)*t) || *t == '/') t++;
        const char *k = t;
        while (*t && *t != '=' && *t != '/' && !isspace((unsigned char)*t)) t++;
        int klen = t - k, i = 0;
        while (isspace((unsigned char)*t)) t++;
        const char *v = t, *end = t;
        if (*t == '=') {
            for (t++; isspace((unsigned char)*t); t++);
            char q = (*t == '"' || *t == '\'') ? *t++ : 0;
            for (v = t; *t && (q ? *t != q : !isspace((unsigned char)*t)); t++);
            end = t;
            if (q && *t) t++;
        } else if (!klen && *t) t++;
        if (klen == (int)strlen(name) && !strncasecmp(k, name, klen)) {
            while (v < end && i < max - 1) {
                if (*v == '&') {
                    unsigned cp = decode(&v);
                    if (cp < 128) out[i++] = cp;
                } else out[i++] = *v++;
            }
            out[i] = 0;
            return 1;
        }
    }
    return 0;
}

static int in(const char *name, const char *list) {
    char k[16];
    snprintf(k, sizeof(k), " %s ", name);
    return strstr(list, k) != NULL;
}

/* <font color>: 0 means keep the normal colour */
static u32 html_color(const char *v) {
    static const char *names[] = {"red", "green", "blue", "navy", "maroon", "purple", "teal", "gray"};
    static const u32 rgb[] = {0xFF0000, 0x008000, 0x0000FF, 0x000080, 0x800000, 0x800080, 0x008080, 0x808080};
    unsigned c = 0;
    for (int i = 0; i < 8; i++) if (!strcasecmp(v, names[i])) c = rgb[i];
    if (v[0] == '#' && strlen(v) == 7) c = strtoul(v + 1, NULL, 16);
    int r = c >> 16 & 255, g = c >> 8 & 255, b = c & 255;
    if (r + g + b > 600) return 0;   /* too light for a white page */
    return b << 16 | g << 8 | r;
}

static void render(char *s) {
    u32 fontc = 0;
    center = linestart = 0;
    char w[72], tag[1024], name[12], val[URL], abs_url[URL];
    int formfirst = 0, n = 0, pre = 0, link = 0, bold = 0, head = 0, depth = 0, cell = 0;
    int list[8] = {0};   /* 0 = bullets, else next number */
    clear_media();
    formact[0] = formq[0] = 0;
    nlinks = col = gap = 0;
    nitems = ntext = docy = 0;
    lineh = 14;
    blank = 1;
    color = BLACK;
    js_reset();
#define FLUSH() do { w[n] = 0; word(w); n = 0; } while (0)
    while (*s) {
        if (*s == '<' && (isalpha((unsigned char)s[1]) || s[1] == '/' || s[1] == '!' || s[1] == '?')) {
            if (!strncmp(s, "<!--", 4)) { char *e = strstr(s + 4, "-->"); if (!e) break; s = e + 3; continue; }
            int t = 0, i = 0;
            char q = 0, last = 0;
            for (s++; *s && (q || *s != '>'); s++) {
                if (q) { if (*s == q) q = 0; }
                else if (last == '=' && (*s == '"' || *s == '\'')) q = *s;
                if (!isspace((unsigned char)*s)) last = *s;
                if (t < (int)sizeof(tag) - 1) tag[t++] = *s;
            }
            tag[t] = 0;
            if (*s) s++;
            int close = tag[0] == '/';
            for (const char *m = tag + close; isalnum((unsigned char)*m) && i < (int)sizeof(name) - 1; m++)
                name[i++] = tolower((unsigned char)*m);
            name[i] = 0;
            if (!i) continue;
            FLUSH();

            if (!close && !strcmp(name, "script")) {
                if (attr(tag, "src", val, URL) && val[0]) {
                    resolve(val, abs_url);
                    add_script_url(abs_url);
                }
                if (t && tag[t - 1] == '/') continue;
                char *e = findi(s, "</script");
                if (!e) break;
                if (!attr(tag, "src", val, URL)) {
                    char saved = *e;
                    *e = 0;
                    js_eval(s);
                    *e = saved;
                }
                s = e;
            } else if (!close && in(name, " style svg template iframe ")) {
                if (t && tag[t - 1] == '/') continue;
                char end[16];
                snprintf(end, sizeof(end), "</%s", name);
                char *e = findi(s, end);
                if (!e) break;
                s = e;
            } else if (!close && !strcmp(name, "title")) {
                char *e = findi(s, "</title");
                if (e) s = e;
            } else if (name[0] == 'h' && name[1] >= '1' && name[1] <= '6' && !name[2]) {
                endline(1);
                head = !close;
            } else if (!strcmp(name, "a")) {
                link = 0;
                if (!close && nlinks < LINKS && attr(tag, "href", val, URL) && val[0] != '#'
                    && strncasecmp(val, "javascript:", 11) && strncasecmp(val, "mailto:", 7)) {
                    val[strcspn(val, "#")] = 0;
                    if (internal && !strncmp(val, "set:", 4)) snprintf(links[nlinks++], URL, "%s", val);
                    else resolve(val, links[nlinks++]);
                    link = 1;
                }
            } else if (!strcmp(name, "center")) {
                endline(0);
                center = !close;
            } else if (!strcmp(name, "font")) {
                char v[16] = "";
                if (!close) attr(tag, "color", v, sizeof(v));
                fontc = html_color(v);
            } else if (!strcmp(name, "form")) {
                formact[0] = 0;
                formfirst = nlinks;
                if (!close) {
                    int post = attr(tag, "method", val, 8) && !strcasecmp(val, "post");
                    if (attr(tag, "action", val, URL) && val[0]) resolve(val, formact);
                    else snprintf(formact, URL, "%s", cur);
                    /* for POST, what follows the tab is sent as the request body */
                    if (post && strlen(formact) < URL - 2) strcat(formact, "\t");
                }
            } else if (!close && !strcmp(name, "input")) {
                char type[16] = "", field[64] = "";
                attr(tag, "type", type, sizeof(type));
                attr(tag, "name", field, sizeof(field));
                if (formact[0] && field[0] && (!strcasecmp(type, "hidden") || !strcasecmp(type, "submit"))) {
                    char hv[128] = "";
                    attr(tag, "value", hv, sizeof(hv));
                    int len = strlen(formact);
                    len += snprintf(formact + len, URL - len, "%c%s=", strpbrk(formact, "?\t") ? '&' : '?', field);
                    for (const char *q = hv; *q && len < URL - 4; q++) {
                        if (isalnum((unsigned char)*q)) formact[len++] = *q, formact[len] = 0;
                        else len += snprintf(formact + len, URL - len, "%%%02X", (unsigned char)*q);
                    }
                    for (int k = formfirst; k < nlinks; k++) {
                        char *tail = strrchr(links[k], '&'), keep[80];
                        if (!tail) tail = strrchr(links[k], '?');
                        if (strncmp(links[k], "form:", 5) || !tail) continue;
                        snprintf(keep, sizeof(keep), "%s", tail + 1);
                        snprintf(links[k], URL, "form:%.400s%c%s", formact, strpbrk(formact, "?\t") ? '&' : '?', keep);
                    }
                }
                if (formact[0] && field[0] && nlinks < LINKS &&
                    (!type[0] || !strcasecmp(type, "text") || !strcasecmp(type, "search"))) {
                    snprintf(links[nlinks++], URL, "form:%.400s%c%s=", formact,
                             strpbrk(formact, "?\t") ? '&' : '?', field);
                    endline(0);
                    color = LINKC;
                    char hint[40] = "Search...", label[80];
                    attr(tag, "placeholder", hint, sizeof(hint));
                    attr(tag, "value", hint, sizeof(hint));   /* keep the searched word in the box */
                    snprintf(label, sizeof(label), " %-34.34s", hint);
                    word(label);
                    gap = 1;
                    word(" Search ");
                    color = BLACK;
                    endline(0);
                }
            } else if (!strcmp(name, "img") || (!close && !strcmp(name, "video"))) {
                /* lazy-loaded thumbnails keep the real address in data-src */
                if (opt_img && (attr(tag, "data-src", val, URL) || attr(tag, "poster", val, URL) ||
                     attr(tag, "src", val, URL)) && strncmp(val, "data:", 5) && !(name[0] == 'v' && strstr(val, ".mp4"))) {
                    resolve(val, abs_url);
                    int slot = add_image_slot(abs_url);
                    if (slot) {
                        endline(0);
                        Item *it = add();
                        if (it) { it->img = slot; it->link = link ? nlinks : 0; }
                        lineh = IH + 4;
                        blank = 0;
                        newline();
                    }
                } else if (attr(tag, "alt", val, 60) && val[0]) {
                    color = link ? LINKC : BLACK;
                    word(val);
                }
            } else if (in(name, " b strong em i ")) {
                bold = !close;
            } else if (!strcmp(name, "br")) {
                if (col) newline();
                else if (!blank) { newline(); blank = 1; }
                gap = 0;
            } else if (!strcmp(name, "hr")) {
                endline(0);
                word("----------------------------------------------------------------------------");
                endline(0);
            } else if (in(name, " ul ol ")) {
                endline(!depth);
                if (close) { if (depth) depth--; }
                else if (depth < 7) list[++depth] = name[0] == 'o';
            } else if (!strcmp(name, "li")) {
                if (!close) {
                    endline(0);
                    for (int j = 1; j < depth; j++) col += 16;
                    char mark[12] = "*";
                    if (list[depth]) snprintf(mark, sizeof(mark), "%d.", list[depth]++);
                    gap = 0;
                    color = BLACK;
                    word(mark);
                    gap = 1;
                }
            } else if (!strcmp(name, "pre")) {
                endline(1);
                pre = !close;
                if (pre && *s == '\n') s++;
            } else if (!strcmp(name, "tr")) {
                endline(0);
                cell = 0;
            } else if (in(name, " td th ")) {
                bold = !close && name[1] == 'h';
                if (!close && cell++) { gap = 1; color = BLACK; word("|"); gap = 1; }
            } else if (in(name, " p blockquote table form dl ")) {
                endline(1);
            } else if (in(name, " div section article header footer nav main aside dt dd caption figure figcaption ")) {
                endline(0);
            }
            color = link ? LINKC : head ? HEADC : fontc ? fontc : bold ? BOLDC : BLACK;
            continue;
        }
        const char *p = s;
        unsigned cp = decode(&p);
        s = (char *)p;
        if (pre && (cp == '\n' || cp == '\t')) {
            FLUSH();
            if (cp == '\n') { newline(); blank = 0; }
            else do w[n++] = ' '; while ((col / 8 + n) % 8);
            FLUSH();
        } else if (!pre && cp < 128 && isspace(cp)) {
            FLUSH();
            gap = 1;
        } else {
            for (const char *r = ascii(cp); *r; r++) {
                w[n++] = *r;
                if (n == 70 || (pre && col / 8 + n >= 72)) FLUSH();
            }
        }
    }
    FLUSH();
#undef FLUSH
}

/* joins a "chunked" reply in place; *done is set if the last chunk arrived */
static int dechunk(char *b, int n, int *done) {
    int r = 0, w = 0;
    *done = 0;
    while (r < n) {
        char *e;
        long size = strtol(b + r, &e, 16);
        if (e == b + r || size < 0) break;
        char *nl = memchr(e, '\n', b + n - e);
        if (!nl) break;
        r = nl + 1 - b;
        if (!size) { *done = 1; break; }
        if (size > n - r) size = n - r;
        memmove(b + w, b + r, size);
        w += size;
        r += size + 2;
    }
    b[w] = 0;
    return w;
}

static int partial;   /* the last reply was cut off, even after retrying */

/* returns body, or NULL after printing why */
static char *fetch(void) {
    int retries = 0;
    partial = 0;
    static char data[URL];   /* POST body, empty for an ordinary request */
    data[0] = 0;
    char *tab = strchr(cur, '\t');
    if (tab) { snprintf(data, URL, "%s", tab + 1); *tab = 0; }
    for (int hop = 0; hop < 10; hop++) {
        if (check_stop()) return NULL;
        char host[256], req[4096], extra[1800] = "", jarline[1500];
        const char *p, *path;
        int tls = !strncmp(cur, "https://", 8);
        int port = tls ? 443 : 80, len = 0, n, s;
        WOLFSSL *ssl = NULL;
        p = cur + (tls ? 8 : 7);
        path = strchr(p, '/');
        snprintf(host, sizeof(host), "%.*s", path ? (int)(path - p) : (int)strlen(p), p);
        if (!path) path = "/";
        char *c = strchr(host, ':');
        if (c) { *c = 0; port = atoi(c + 1); }
        status("Loading %.50s... (F9 stop)", cur);
        struct hostent *he = gethostbyname(host);
        if (!he) { status("Cannot find that site"); return NULL; }
        if (check_stop()) return NULL;
        struct sockaddr_in a;
        memset(&a, 0, sizeof(a));
        a.sin_family = AF_INET;
        a.sin_port = htons(port);
        memcpy(&a.sin_addr, he->h_addr_list[0], 4);
        s = socket(AF_INET, SOCK_STREAM, 0);
        if (s < 0 || connect(s, (struct sockaddr *)&a, sizeof(a)) < 0) {
            status("Connection failed");
            if (s >= 0) disconnect(s);
            return NULL;
        }
        get_cookies(cur, jarline, sizeof(jarline), 0);
        if (jarline[0]) snprintf(extra, sizeof(extra), "Cookie: %s\r\n", jarline);
        if (data[0]) snprintf(extra + strlen(extra), sizeof(extra) - strlen(extra), "Content-Type: application/x-www-form-urlencoded\r\n"
                              "Content-Length: %d\r\n", (int)strlen(data));
        n = snprintf(req, sizeof(req), "%s %s HTTP/1.0\r\nHost: %s\r\nUser-Agent: %s\r\n"
                     "Accept: text/html,image/webp,*/*\r\nAccept-Encoding: identity\r\nConnection: close\r\n%s\r\n%s", data[0] ? "POST" : "GET", path, host,
                     /* S60Tube is made for Nokia phones and may refuse other browsers */
                     strstr(host, "s60tube") ? "Mozilla/5.0 (SymbianOS/9.2; U; Series60/3.1 NokiaE51-1/200.34.36; "
                     "Profile/MIDP-2.0 Configuration/CLDC-1.1) AppleWebKit/413 (KHTML, like Gecko) Safari/413"
                     : "PS2Browser/1", extra, data);
        if (tls) {
            ssl = wolfSSL_new(ctx);
            if (!ssl) { status("HTTPS setup failed"); disconnect(s); return NULL; }
#ifdef HAVE_SNI
            wolfSSL_UseSNI(ssl, WOLFSSL_SNI_HOST_NAME, host, strlen(host));
#endif
            wolfSSL_SetIOReadCtx(ssl, &s);
            wolfSSL_SetIOWriteCtx(ssl, &s);
            if (wolfSSL_connect(ssl) != WOLFSSL_SUCCESS) {
                status("Secure connection error %d", wolfSSL_get_error(ssl, 0));
                wolfSSL_free(ssl);
                disconnect(s);
                return NULL;
            }
            wolfSSL_write(ssl, req, n);
            while (len < PAGE_MAX && !check_stop() && (n = wolfSSL_read(ssl, page + len, PAGE_MAX - len)) > 0) len += n;
            wolfSSL_free(ssl);
        } else {
            send(s, req, n, 0);
            while (len < PAGE_MAX && !check_stop() && (n = recv(s, page + len, PAGE_MAX - len, 0)) > 0) len += n;
        }
        disconnect(s);
        if (stop_loading) return NULL;
        page[len] = 0;
        char *body = strstr(page, "\r\n\r\n");
        if (!body) { status("Bad reply from server"); return NULL; }
        *body = 0;
        body += 4;
        for (char *sc = page; (sc = findi(sc, "\r\nSet-Cookie:")); ) {
            sc += 13;
            char *end = sc + strcspn(sc, "\r\n"), saved = *end;
            *end = 0;
            set_cookie(sc, cur, 0);
            *end = saved;
        }
        char *loc = findi(page, "\r\nLocation:");
        blen = len - (int)(body - page);
        if (!loc || !strchr("3", page[9])) {
            int cut = 0;
            char *cl = findi(page, "\r\nContent-Length:");
            if (findi(page, "\r\nTransfer-Encoding: chunked")) {
                int done;
                blen = dechunk(body, blen, &done);
                cut = !done;
            } else if (cl) cut = blen < atoi(cl + 17);
            if (cut && len < PAGE_MAX && retries < 2) { retries++; hop--; continue; }
            partial = cut || len >= PAGE_MAX;
            return body;
        }
        char to[URL], next[URL];
        for (loc += 11; *loc == ' '; loc++);
        snprintf(to, URL, "%.*s", (int)strcspn(loc, "\r\n"), loc);
        resolve(to, next);
        strcpy(cur, next);
        data[0] = 0;   /* follow redirects with an ordinary request */
    }
    status("Too many redirects");
    return NULL;
}

/* words instead of an address: search with FrogFind (plain HTTP) */
static void search(const char *q) {
    int n = snprintf(cur, URL, "http://frogfind.com/?q=");
    for (; *q && n < URL - 4; q++) {
        if (isalnum((unsigned char)*q)) cur[n++] = *q;
        else n += snprintf(cur + n, URL - n, "%%%02X", (unsigned char)*q);
    }
    cur[n] = 0;
}

static int network(void) {
    ip4_addr_t ip, nm, gw;
    t_ip_info info;
    NetManInit();
    ip4_addr_set_zero(&ip); ip4_addr_set_zero(&nm); ip4_addr_set_zero(&gw);
    ps2ipInit(&ip, &nm, &gw);
    if (ps2ip_getconfig("sm0", &info) >= 0) { info.dhcp_enabled = 1; ps2ip_setconfig(&info); }
    for (int i = 0; i < 30; i++) {
        sleep(1);
        if (ps2ip_getconfig("sm0", &info) >= 0 && info.ipaddr.s_addr) return 1;
        scr_printf(".");
    }
    return 0;
}

static void load(void) {
    static char old[URL];
    stop_loading = 0;
    char *body = fetch();
    if (!body) {
        if (stop_loading) status("Stopped");
        return;
    }
    scroll = 0;
    render(body);
    present();
    strcpy(old, cur);
    for (int i = 0; opt_js && i < nscripts; i++) {
        if (check_stop()) { status("Stopped"); return; }
        strcpy(cur, ext_scripts[i]);
        status("Script %d/%d... (F9 stop)", i + 1, nscripts);
        char *js_body = fetch();
        strcpy(cur, old);
        if (stop_loading) { status("Stopped"); return; }
        if (js_body && blen < 256 * 1024) js_eval(js_body);
    }
    int used = 0, skipped = 0;
    for (int i = 0; i < nimgs; i++) {
        if (check_stop()) { status("Stopped"); return; }
        int w, h, c;
        strcpy(cur, imgs[i]);
        status("Picture %d/%d... (F9 stop)", i + 1, nimgs);
        unsigned char *b = (unsigned char *)fetch(), *p;
        strcpy(cur, old);
        if (stop_loading) { status("Stopped"); return; }
        if (!b || !thumbs || !thumbs[i]) continue;
        int webp = blen > 12 && !memcmp(b, "RIFF", 4) && !memcmp(b + 8, "WEBP", 4);
        if (webp ? !WebPGetInfo(b, blen, &w, &h) : !stbi_info_from_memory(b, blen, &w, &h, &c)) continue;
        if ((long long)w * h > 1200000) { skipped++; continue; }
        p = webp ? WebPDecodeRGBA(b, blen, &w, &h) : stbi_load_from_memory(b, blen, &w, &h, &c, 4);
        if (!p) { skipped++; continue; }
        /* real size; only shrink if wider than the screen */
        int tw = w, th = h;
        if (tw > WIDTH) { tw = WIDTH; th = h * WIDTH / w; }
        if (th < 1) th = 1;
        u32 *pic = NULL;
        if (used + tw * th * 4 <= IMG_RAM) pic = malloc((tw * th + 2) * sizeof(u32));
        if (!pic) { skipped++; if (webp) WebPFree(p); else stbi_image_free(p); continue; }
        used += tw * th * 4;
        pic[0] = tw; pic[1] = th;
        for (int j = 0; j < th; j++)
            for (int k = 0; k < tw; k++)
            {   /* transparent parts show the white page */
                const unsigned char *s = p + ((j * h / th) * w + k * w / tw) * 4;
                unsigned a = s[3], bg = 255 * (255 - a);
                pic[2 + j * tw + k] = (s[0] * a + bg) / 255 | (s[1] * a + bg) / 255 << 8 |
                                      (s[2] * a + bg) / 255 << 16;
            }
        int delta = th - (int)thumbs[i][1];
        free(thumbs[i]);
        thumbs[i] = pic;
        /* move everything below this picture */
        for (int m = 0; m < nitems; m++)
            if (items[m].img == i + 1) {
                for (int q = 0; q < nitems; q++)
                    if (items[q].y > items[m].y) items[q].y += delta;
                docy += delta;
                break;
            }
        if (webp) WebPFree(p); else stbi_image_free(p);
        present();
    }
    if (skipped) status("Done. %d pictures skipped (not enough RAM)", skipped);
    else status(stop_loading ? "Stopped" : "Done");
}

static int is_audio(const char *u) {
    static const char *ext[] = {"mp3","mp2","wav","aif","aiff","au","snd","ogg","flac","raw","pcm"};
    char path[URL];
    snprintf(path, URL, "%.*s", (int)strcspn(u, "?#"), u);
    char *dot = strrchr(path, '.');
    for (int i = 0; dot && i < 11; i++)
        if (!strcasecmp(dot + 1, ext[i])) return 1;
    return 0;
}

static struct audsrv_fmt_t afmt;

/* returns 0 to stop: user pressed F9, or a format the PS2 cannot play */
static int out(const short *pcm, int frames, int channels, int rate) {
    if (check_stop() || channels < 1 || channels > 2) return 0;
    if (afmt.freq != rate || afmt.channels != channels) {
        afmt.freq = rate; afmt.bits = 16; afmt.channels = channels;
        if (audsrv_set_format(&afmt)) { afmt.freq = 0; return 0; }
    }
    int bytes = frames * channels * 2;
    audsrv_wait_audio(bytes);
    audsrv_play_audio((const char *)pcm, bytes);
    return 1;
}

static unsigned be32(const unsigned char *p) {
    return (unsigned)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3];
}

static void play(const char *url) {
    static char old[URL];
    static short pcm[4096];
    stop_loading = 0;
    strcpy(old, cur);
    snprintf(cur, URL, "%s", url);
    unsigned char *d = (unsigned char *)fetch();
    int raw = findi(cur, ".raw") || findi(cur, ".pcm");
    strcpy(cur, old);
    if (!d) return;
    int left = blen, n;
    drwav wav;
    afmt.freq = 0;
    audsrv_set_volume(MAX_VOLUME);
    status("Playing... (F9 stop)");
    if (raw) {
        /* no header: assume 44100 Hz, 16-bit stereo */
        for (int off = 0; off + 4096 <= left; off += 4096) {
            memcpy(pcm, d + off, 4096);
            if (!out(pcm, 1024, 2, 44100)) break;
        }
    } else if (left > 24 && !memcmp(d, ".snd", 4)) {
        unsigned off = be32(d + 4), enc = be32(d + 12), rate = be32(d + 16), ch = be32(d + 20);
        int size = enc == 1 ? 1 : enc == 3 ? 2 : 0;   /* mu-law or 16-bit */
        while (size && (ch == 1 || ch == 2) && off < (unsigned)left) {
            for (n = 0; n < 2048 && off + size <= (unsigned)left; n++, off += size) {
                if (size == 2) pcm[n] = d[off] << 8 | d[off + 1];
                else {
                    int u = ~d[off] & 255;
                    int v = ((((u & 15) << 3) + 132) << ((u >> 4) & 7)) - 132;
                    pcm[n] = u & 128 ? -v : v;
                }
            }
            if (!n || !out(pcm, n / ch, ch, rate)) break;
        }
    } else if (left > 4 && !memcmp(d, "fLaC", 4)) {
        drflac *f = drflac_open_memory(d, left, NULL);
        if (f && f->channels <= 2)
            while ((n = drflac_read_pcm_frames_s16(f, 1024, pcm)) > 0 && out(pcm, n, f->channels, f->sampleRate));
        if (f) drflac_close(f);
    } else if (left > 4 && !memcmp(d, "OggS", 4)) {
        int err;
        stb_vorbis *v = stb_vorbis_open_memory(d, left, &err, NULL);
        if (v) {
            stb_vorbis_info i = stb_vorbis_get_info(v);
            if (i.channels <= 2)
                while ((n = stb_vorbis_get_samples_short_interleaved(v, i.channels, pcm, 2048)) > 0 &&
                       out(pcm, n, i.channels, i.sample_rate));
            stb_vorbis_close(v);
        }
    } else if (drwav_init_memory(&wav, d, left, NULL)) {   /* WAV, AIFF, ADPCM */
        if (wav.channels <= 2)
            while ((n = drwav_read_pcm_frames_s16(&wav, 1024, pcm)) > 0 && out(pcm, n, wav.channels, wav.sampleRate));
        drwav_uninit(&wav);
    } else {   /* MP3, MP2 */
        static mp3dec_t dec;
        mp3dec_frame_info_t info;
        mp3dec_init(&dec);
        while (left > 0) {
            n = mp3dec_decode_frame(&dec, d, left, pcm, &info);
            if (!info.frame_bytes) break;
            d += info.frame_bytes;
            left -= info.frame_bytes;
            if (n && !out(pcm, n, info.channels, info.hz)) break;
        }
    }
    audsrv_stop_audio();
    status(afmt.freq ? "Stopped playing" : "Cannot play this file");
}

static void visit(const char *to) {
    if (is_audio(to)) { play(to); return; }
    static char next[URL];
    snprintf(next, URL, "%s", to);
    if (cur[0]) {
        if (nhist == 16) { memmove(hist[0], hist[1], 15 * URL); nhist--; }
        strcpy(hist[nhist++], cur);
    }
    strcpy(cur, next);
    load();
}

static void back(void) {
    if (!nhist) return;
    strcpy(cur, hist[--nhist]);
    load();
}

static void go(void) {
    static char to[URL];
    editing = 0;
    if (!addr[0]) return;
    /* something like google.com is always an address, even in a page's box */
    if (!strchr(addr, ' ') && strchr(addr, '.')) formq[0] = 0;
    if (formq[0]) {
        /* Google's results need full JavaScript, so use FrogFind for them */
        if (strstr(formq, "google.")) {
            static char keep2[URL];
            strcpy(keep2, cur);
            search(addr);
            strcpy(to, cur);
            strcpy(cur, keep2);
        } else {
            int n = snprintf(to, URL, "%s", formq);
            for (const char *q = addr; *q && n < URL - 4; q++) {
                if (isalnum((unsigned char)*q)) to[n++] = *q;
                else n += snprintf(to + n, URL - n, "%%%02X", (unsigned char)*q);
            }
            to[n] = 0;
        }
        formq[0] = 0;
        visit(to);
        return;
    }
    if (strstr(addr, "://")) snprintf(to, URL, "%s", addr);
    else if (strchr(addr, ' ') || !strchr(addr, '.')) {
        static char keep[URL];
        strcpy(keep, cur);
        search(addr);
        strcpy(to, cur);
        strcpy(cur, keep);
    } else snprintf(to, URL, "http://%.500s", addr);
    visit(to);
}

/* link number under the pointer, or 0 */
static int hover(void) {
    if (py < TOP || py >= BOT) return 0;
    for (int n = 0; n < nitems; n++) {
        Item *it = &items[n];
        if (!it->link) continue;
        int x = 24 + it->x, y = TOP + it->y - scroll;
        int w = it->img ? (int)thumbs[it->img - 1][0] : 8 * it->scale * (int)strlen(text + it->text);
        int h = it->img ? (int)thumbs[it->img - 1][1] : 12 * it->scale;
        if (px >= x && px < x + w && py >= y && py < y + h) return it->link;
    }
    return 0;
}

static void scroll_by(int move) {
    int max = docy + lineh - (BOT - TOP);
    scroll += move;
    if (scroll > max) scroll = max;
    if (scroll < 0) scroll = 0;
}

static void settings_page(void) {
    static char html[600];
    snprintf(html, sizeof(html), "<h1>Settings</h1><p>Click a line to change it.</p>"
             "<p><a href=set:js>JavaScript: %s</a></p><p><a href=set:img>Pictures: %s</a></p>"
             "<p><a href=set:cookie>Cookies: %s</a></p><p><a href=set:close>Back to the page</a></p>",
             opt_js ? "ON" : "OFF", opt_img ? "ON" : "OFF", opt_cookie ? "ON" : "OFF");
    editing = 0;
    scroll = 0;
    internal = 1;
    render(html);
    internal = 0;
    present();
}

static void setting(const char *s) {
    if (!strcmp(s, "set:js")) opt_js = !opt_js;
    else if (!strcmp(s, "set:img")) opt_img = !opt_img;
    else if (!strcmp(s, "set:cookie")) opt_cookie = !opt_cookie;
    else if (cur[0]) { load(); return; }
    else {
        static char empty[] = "<p>Press F4 or Triangle to type an address.</p>";
        render(empty);
        scroll = 0;
        return;
    }
    settings_page();
}

static void click(void) {
    int link = hover();
    if (link && !strncmp(links[link - 1], "set:", 4)) { setting(links[link - 1]); return; }
    if (link && !strncmp(links[link - 1], "form:", 5)) {
        /* pressing Search after typing sends it */
        if (editing && addr[0] && !strcmp(formq, links[link - 1] + 5)) { go(); return; }
        snprintf(formq, URL, "%s", links[link - 1] + 5);
        editing = 1; addr[0] = 0;
        return;
    }
    int gobtn = py >= 14 && py < 40 && px >= 566 && px < 616;
    if (py < TOP && !(gobtn && editing)) formq[0] = 0;
    if (py >= 16 && py < 38 && px >= 24 && px < 72) { editing = 0; back(); }
    else if (py >= 16 && py < 38 && px >= 80 && px < 562) { editing = 1; addr[0] = 0; }
    else if (py >= 14 && py < 40 && px >= 566 && px < 616) { if (editing) go(); else { editing = 1; addr[0] = 0; } }
    else if (link) { editing = 0; visit(links[link - 1]); }
}

/* USB key code to character, US layout; 0 if it does not type anything */
static char typed(int k, int shift) {
    static const char plain[] = "abcdefghijklmnopqrstuvwxyz1234567890\n\033\b\t -=[]\\#;'`,./";
    static const char upper[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZ!@#$%^&*()\n\033\b\t _+{}|~:\"~<>?";
    if (k >= 4 && k <= 56) return (shift ? upper : plain)[k - 4];
    if (k == 88) return '\n';  /* keypad Enter */
    return 0;
}

static char padbuf[256] __attribute__((aligned(64)));

/* save a link, or this page, to the USB flash drive */
static void download(const char *url) {
    static char old[URL], path[96];
    char name[64];
    int n = 0;
    if (!url[0] || !strncmp(url, "form:", 5) || !strncmp(url, "set:", 4)) return;
    stop_loading = 0;
    strcpy(old, cur);
    snprintf(cur, URL, "%s", url);
    char *body = fetch();
    const char *host = strstr(cur, "://"), *p = strrchr(cur, '/');
    if (p && host && p > host + 2)
        for (p++; *p && *p != '?' && *p != '#' && n < 60; p++)
            name[n++] = isalnum((unsigned char)*p) || strchr("._-", *p) ? *p : '_';
    name[n] = 0;
    strcpy(cur, old);
    if (!body) return;
    if (strncmp(page + 9, "200", 3)) { status("Server refused the download"); return; }
    if (partial) { status("Download incomplete (limit 4 MB)"); return; }
    snprintf(path, sizeof(path), "mass:/%s", n ? name : "page.htm");
    FILE *f = fopen(path, "wb");
    if (!f) { status("No USB flash drive found"); return; }
    int ok = fwrite(body, 1, blen, f) == (size_t)blen;
    if (fclose(f)) ok = 0;
    status(ok ? "Saved %s" : "Could not save %s", path);
}

/* what to save: the photo under the pointer, else the link, else the page */
static const char *target(void) {
    for (int n = 0; n < nitems; n++) {
        Item *it = &items[n];
        if (!it->img || py < TOP || py >= BOT) continue;
        int x = 24 + it->x, y = TOP + it->y - scroll;
        if (px >= x && px < x + (int)thumbs[it->img - 1][0] && py >= y && py < y + (int)thumbs[it->img - 1][1])
            return imgs[it->img - 1];
    }
    return hover() ? links[hover() - 1] : cur;
}

/* 480p: needs a component cable, stays black on the yellow one */
static void toggle_480p(void) {
    static int on;
    on = !on;
    if (on) {
        graph_set_mode(GRAPH_MODE_NONINTERLACED, GRAPH_MODE_HDTV_480P, GRAPH_MODE_FRAME, GRAPH_DISABLE);
        graph_set_screen(0, 0, W, H);
        graph_set_bgcolor(0, 0, 0);
        graph_set_framebuffer_filtered(0, W, GS_PSM_32, 0, 0);
        graph_enable_output();
    } else
        graph_initialize(0, W, H, GS_PSM_32, 0, 0);
}

static void browse(void) {
    unsigned last = 0;
    int analog = 0, over = 0, arrows = 0, shift = 0, speed = 3;
    for (;;) {
        int dirty = 0, n;
        unsigned down = 0, held = 0;
        kbd_rawkey k;
        struct padButtonStatus b;
        int st = padGetState(0, 0);
        if (st == PAD_STATE_STABLE || st == PAD_STATE_FINDCTP1) {
            if (!analog) { padSetMainMode(0, 0, PAD_MMODE_DUALSHOCK, PAD_MMODE_LOCK); analog = 1; }
            else if (padRead(0, 0, &b)) {
                held = 0xffff ^ b.btns;
                down = held & ~last;
                last = held;
                if ((b.mode >> 4) == 7) {
                    int dx = b.ljoy_h - 128, dy = b.ljoy_v - 128;
                    if (abs(dx) > 64) { px += dx / 12; dirty = 1; }
                    if (abs(dy) > 64) { py += dy / 12; dirty = 1; }
                }
            }
        }
        if (held & PAD_LEFT) { px -= 6; dirty = 1; }
        if (held & PAD_RIGHT) { px += 6; dirty = 1; }
        int move = 0;
        if (held & PAD_UP) move = -24;
        if (held & PAD_DOWN) move = 24;
        if (down & PAD_L1) move = -(BOT - TOP - 24);
        if (down & PAD_R1) move = BOT - TOP - 24;
        if (down & PAD_TRIANGLE) { formq[0] = 0; editing = 1; addr[0] = 0; dirty = 1; }
        if (down & PAD_CIRCLE) { editing = 0; back(); dirty = 1; }
        if (down & PAD_CROSS) { click(); dirty = 1; }
        if (down & PAD_SQUARE) { download(target()); dirty = 1; }
        if (down & PAD_SELECT) { toggle_480p(); dirty = 1; }
        if (down & PAD_START) { settings_page(); dirty = 1; }
        while (PS2KbdReadRaw(&k) > 0) {
            int on = k.state == PS2KBD_RAWKEY_DOWN, bit = 0;
            if (k.key == 0xE1) shift = on ? shift | 1 : shift & ~1;
            if (k.key == 0xE5) shift = on ? shift | 2 : shift & ~2;
            if (k.key >= 0x4F && k.key <= 0x52) bit = 1 << (k.key - 0x4F);  /* right left down up */
            arrows = on ? arrows | bit : arrows & ~bit;
            if (!on || bit) continue;
            dirty = 1;
            if (k.key == 0x3B) { download(target()); dirty = 0; } /* F2 */
            else if (k.key == 0x45) toggle_480p();                  /* F12 */
            else if (k.key == 0x3C) settings_page();                /* F3 */
            else if (k.key == 0x3A) click();                                      /* F1 */
            else if (k.key == 0x3D) { formq[0] = 0; editing = 1; addr[0] = 0; } /* F4 */
            else if (k.key == 0x3E) { editing = 0; back(); }                 /* F5 */
            else if (k.key == 0x42) { stop_loading = 1; status("Stopped"); } /* F9: Stop */
            else if (k.key == 0x43) { if (cur[0]) { editing = 0; load(); } } /* F10: Reload */
            else if (k.key == 0x4B) move = -(BOT - TOP - 24);                /* Page Up */
            else if (k.key == 0x4E) move = BOT - TOP - 24;                   /* Page Down */
            else {
                char c = typed(k.key, shift);
                if (!c) continue;
                if (!editing) { formq[0] = 0; editing = 1; addr[0] = 0; if (c == '\n') continue; }
                n = strlen(addr);
                if (c == '\n') go();
                else if (c == 27) editing = 0;
                else if (c == '\b') { if (n) addr[n - 1] = 0; }
                else if (c >= 32 && n < URL - 8) { addr[n] = c; addr[n + 1] = 0; }
            }
        }
        /* held arrows move the pointer, faster the longer they are held */
        if (arrows) {
            if (arrows & 1) px += speed;
            if (arrows & 2) px -= speed;
            if (arrows & 4) py += speed;
            if (arrows & 8) py -= speed;
            if (speed < 12) speed++;
            dirty = 1;
        } else speed = 3;
        if (px < 0) px = 0;
        if (py < 0) py = 0;
        if (px > W - 12) px = W - 12;
        if (py > H - 12) py = H - 12;
        if (move) { scroll_by(move); dirty = 1; }
        if (dirty) {
            int link = hover();
            if (link != over) { over = link; snprintf(msg, 74, "%s", link ? links[link - 1] : ""); }
            present();
        }
        usleep(16000);
    }
}

int main(void) {
    SifInitRpc(0);
    while (!SifIopReset("", 0));
    while (!SifIopSync());
    SifInitRpc(0);
    SifLoadFileInit();
    sbv_patch_enable_lmb();
    init_scr();
    scr_setCursor(0);
    LOAD(dev9_irx); LOAD(netman_irx); LOAD(smap_irx); LOAD(usbd_irx); LOAD(kbd_irx);
    LOAD(iomanx_irx); LOAD(filexio_irx); LOAD(bdm_irx); LOAD(fatfs_irx); LOAD(usbmass_irx);
    SifLoadModule("rom0:SIO2MAN", 0, NULL);
    SifLoadModule("rom0:PADMAN", 0, NULL);
    SifLoadModule("rom0:LIBSD", 0, NULL);
    LOAD(audsrv_irx);
    audsrv_init();
    padInit(0);
    padPortOpen(0, 0, padbuf);
    PS2KbdInit();
    PS2KbdSetReadmode(PS2KBD_READMODE_RAW);
    PS2KbdSetBlockingMode(PS2KBD_NONBLOCKING);
    scr_printf("Connecting to network");
    if (!network()) { scr_printf("\nNo network. Check the cable and restart.\n"); SleepThread(); }
    scr_printf(" OK\n");
    wolfSSL_Init();
    ctx = wolfSSL_CTX_new(wolfTLS_client_method());
    if (!ctx) { scr_printf("HTTPS setup failed\n"); SleepThread(); }
    /* certificates are NOT checked: do not enter passwords */
    wolfSSL_CTX_set_verify(ctx, WOLFSSL_VERIFY_NONE, 0);
    wolfSSL_CTX_SetIORecv(ctx, net_recv);
    wolfSSL_CTX_SetIOSend(ctx, net_send);
    static char home[] = "<h1>PS2 Browser - version 10</h1><p>Type words to search, or an address, then press Enter.</p>"
        "<ul><li>Arrows: move pointer<li>F1: click<li>F2: download<li>F3 or START: settings<li>F4: new address<li>F5: back<li>F9: stop loading<li>F10: reload<li>Page Up/Down: scroll</ul>"
        "<script>document.write('<p>JavaScript engine: Duktape active!</p>');</script>";
    render(home);
    present();
    browse();
}
