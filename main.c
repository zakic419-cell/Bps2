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
#include <time.h>
#include <dirent.h>
#define NEWLIB_PORT_AWARE   /* the PS2SDK requires this to use fileXio directly */
#include <fileXio_rpc.h>
#include <sys/stat.h>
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
#define PL_MPEG_IMPLEMENTATION
#include "pl_mpeg.h"
#define IRX(n) extern unsigned char n[]; extern unsigned int size_##n;
IRX(dev9_irx) IRX(netman_irx) IRX(smap_irx) IRX(usbd_irx) IRX(kbd_irx) IRX(audsrv_irx) IRX(iomanx_irx) IRX(filexio_irx) IRX(bdm_irx) IRX(fatfs_irx) IRX(usbmass_irx)
#define LOAD(n) SifExecModuleBuffer(n, size_##n, 0, NULL, NULL)

#define PAGE_MAX (8*1024*1024)
#define LINKS 1500
#define URL 512
static char page[PAGE_MAX + 1], links[LINKS][URL], cur[URL], hist[16][URL];
static int nlinks, nhist;
static int opt_js = 1, opt_img = 1, opt_cookie = 1, opt_css = 1;
static int keep_css, pagebg = 0xFFFFFF;   /* settings (F3 or START) */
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

typedef struct { short x, link, img, scale; int y, text; u32 color; char style; } Item;  /* 1 underline, 2 strike */
static Item items[ITEMS];
static char text[TEXT];
static int nitems, ntext, scroll, px = 320, py = 224, editing;
static char addr[URL], msg[80];
/* forms: every box keeps what was typed until a button sends it */
enum { F_TEXT, F_PASS, F_AREA, F_HIDDEN, F_CHECK, F_RADIO, F_SUBMIT, F_SELECT, F_FILE };
#define FIELDS 200
#define FORMS 16
static struct { short form, type, on, opt, nopt, sel; char name[64], value[512]; } fields[FIELDS];
static char optpool[16384];     /* "label\0value\0" for every <option> */
static int optlen;
static char *postraw;            /* a form with a file in it */
static int postrawlen;
static struct { char action[URL]; int post, multi; } forms[FORMS];
static int nfields, nforms, curform = -1;
static int editf = -1;           /* the box being typed in, or -1 */
static char postbody[4096];      /* sent with the next request */
static u32 fb[W * H];
static u32 **thumbs = NULL;
static int thumbs_cap = 0;

/* moving GIFs: every frame is kept, already scaled to screen size */
#define ANIMS 16
static struct { int img, n, cur, *delay; u32 *px; clock_t next; } anims[ANIMS];
static int nanims;

static void clear_media(void) {
    for (int i = 0; i < nanims; i++) { free(anims[i].px); free(anims[i].delay); }
    nanims = 0;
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

static int luma(u32 c) {   /* colours are stored as BGR */
    return ((c & 255) * 3 + (c >> 8 & 255) * 6 + (c >> 16 & 255)) / 10;
}

/* the label of option n of a list */
static const char *option(int f, int n) {
    const char *p = optpool + fields[f].opt;
    while (n--) { p += strlen(p) + 1; p += strlen(p) + 1; }
    return p;
}

static void paint(void) {
    rect(0, 0, W, H, pagebg);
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
        if (it->link && !strncmp(links[it->link - 1], "fld:", 4)) {
            int f = atoi(links[it->link - 1] + 4), bw = 8 * strlen(s), type = fields[f].type;
            if (y - 2 < TOP || y + 14 >= BOT) continue;
            if (type == F_CHECK || type == F_RADIO) {
                const char *mark = type == F_CHECK ? (fields[f].on ? "[x]" : "[_]") : (fields[f].on ? "(o)" : "( )");
                draw(24 + it->x, y, mark, BLACK, 1, TOP, BOT);
                continue;
            }
            if (type == F_SELECT || type == F_FILE) {
                char box[80];
                const char *v = fields[f].value;
                if (type == F_SELECT) v = fields[f].nopt ? option(f, fields[f].sel) : "";
                else if (!v[0]) v = "Choose file";
                else if (strrchr(v, '/')) v = strrchr(v, '/') + 1;
                snprintf(box, sizeof(box), "%.*s", bw / 8 - (type == F_SELECT ? 2 : 0), v);
                rect(22 + it->x, y - 2, bw + 4, 16, 0x606060);
                rect(24 + it->x, y, bw, 12, 0xD0D0D0);
                draw(24 + it->x, y, box, BLACK, 1, TOP, BOT);
                if (type == F_SELECT) draw(24 + it->x + bw - 8, y, "v", BLACK, 1, TOP, BOT);
                continue;
            }
            rect(22 + it->x, y - 2, bw + 4, 16, f == editf && editing ? LINKC : 0x606060);
            rect(24 + it->x, y, bw, 12, type == F_SUBMIT ? 0xD0D0D0 : WHITE);
            if (type == F_SUBMIT) { draw(24 + it->x, y, s, BLACK, 1, TOP, BOT); continue; }
            const char *v = f == editf && editing ? addr : fields[f].value;
            int len = strlen(v), room = bw / 8 - 1;
            char box[80];
            snprintf(box, sizeof(box), "%.*s%s", room, v + (len > room ? len - room : 0), f == editf && editing ? "_" : "");
            if (type == F_PASS) for (char *q = box; *q && *q != '_'; q++) *q = '*';
            draw(24 + it->x, y, box, BLACK, 1, TOP, BOT);
            continue;
        }
        u32 ink = it->color;   /* never draw text the same shade as the page */
        if (abs(luma(ink) - luma(pagebg)) < 60) ink = luma(pagebg) > 128 ? BLACK : WHITE;
        draw(24 + it->x, y, s, ink, it->scale, TOP, BOT);
        int sw = 8 * it->scale * strlen(s);
        if ((it->style & 1) && y + 11 >= TOP && y + 11 < BOT) rect(24 + it->x, y + 11, sw, 1, ink);
        if ((it->style & 2) && y + 5 >= TOP && y + 5 < BOT) rect(24 + it->x, y + 5, sw, 1, ink);
        if (it->link && !(it->style & 4) && y + 11 >= TOP && y + 11 < BOT) rect(24 + it->x, y + 11, sw, 1, ink);
    }
    /* toolbar */
    rect(0, 0, W, TOP - 4, GREY);
    rect(24, 16, 48, 22, WHITE);
    draw(32, 19, "<--", nhist ? BLACK : 0x909090, 1, 0, H);
    /* address bar, plus the GO button */
    rect(78, 14, 484, 26, editing && editf < 0 ? LINKC : 0x808080);
    rect(80, 16, 480, 22, WHITE);
    rect(566, 14, 50, 26, LINKC);
    draw(575, 19, "GO", WHITE, 1, 0, H);
    int bar = editing && editf < 0;
    const char *a = bar ? addr : cur[0] ? cur : "Search or type URL";
    int len = strlen(a);
    char shown[70];
    snprintf(shown, sizeof(shown), "%.57s%s", bar && len > 57 ? a + len - 57 : a, bar ? "_" : "");
    draw(88, 19, shown, BLACK, 1, 0, H);
    rect(0, BOT, W, H - BOT, GREY);
    draw(24, BOT + 1, msg, BLACK, 1, 0, H);
}

static void flip_rows(int from, int to) {
    for (int y = 0; y < H; y += 64) {
        if (y + 64 <= from || y >= to) continue;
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
}

static void flip(void) { flip_rows(0, H); }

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
    flip();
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

static int center, palign, linestart, indent, style;  /* align: 1 centre, 2 right */

static void newline(void) {
    if (linestart > nitems) linestart = 0;
    int al = palign ? palign : center;
    if (al && col > indent && col < WIDTH)
        for (int i = linestart; i < nitems; i++) items[i].x += al == 2 ? WIDTH - col : (WIDTH - col) / 2;
    linestart = nitems;
    docy += lineh;
    lineh = 14;
    col = indent;
}

static void set_indent(int d) {
    int empty = col <= indent;
    indent += d;
    if (indent < 0) indent = 0;
    if (indent > 320) indent = 320;
    if (empty) col = indent;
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
    if (!strncmp(h, "mass:", 5)) { snprintf(out, URL, "%s", h); return; }
    if (!strncmp(cur, "mass:", 5) && !strstr(h, "://")) {
        const char *slash = strrchr(cur, '/');
        snprintf(out, URL, "%.*s%.250s", slash ? (int)(slash + 1 - cur) : 0, cur, h);
        return;
    }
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
    if (strncmp(out, "mass:", 5)) tidy(out);
}

/* ---- HTML ---- */

static int gap, blank, color = BLACK;
static int ccolor = -1, acolor = -1, csize;   /* set by CSS */

/* put text on the line; gap means there was white space before it */

static void word(const char *w) {
    int n = strlen(w), sc = csize ? csize : color == HEADC ? 2 : 1, sp;
    if (!n) return;
    sp = gap && col > indent ? 8 * sc : 0;
    if (col > indent && col + 8 * sc * n + sp > WIDTH) { newline(); sp = 0; }
    col += sp;
    Item *it = ntext + n + 1 <= TEXT ? add() : NULL;
    if (it) {
        it->text = ntext;
        int over = color == LINKC ? acolor : ccolor;
        it->color = over >= 0 ? (u32)over : (u32)color;
        it->scale = sc;
        it->style = style;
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
    if (col > indent) newline();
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

    /* common things websites expect, written in JavaScript */
    static const char *prelude =
        "var self=window;\n"
        "window.navigator={userAgent:'PS2Browser/1.0',language:'en',cookieEnabled:true,onLine:true};\n"
        "window.screen={width:640,height:480};\n"
        "window.innerWidth=640;window.innerHeight=480;\n"
        "window.__q=[];\n"
        "window.setTimeout=function(f){if(__q.length<50)__q.push(f);return __q.length;};\n"
        "window.setInterval=window.setTimeout;\n"
        "window.requestAnimationFrame=window.setTimeout;\n"
        "window.clearTimeout=window.clearInterval=function(i){if(i>0)__q[i-1]=null;};\n"
        "window.__run=function(){for(var i=0;i<__q.length&&i<50;i++){try{if(typeof __q[i]=='function')__q[i]();}catch(e){}}__q=[];};\n"
        "window.addEventListener=function(n,f){if(n=='load'||n=='DOMContentLoaded')setTimeout(f);};\n"
        "window.removeEventListener=function(){};\n"
        "(function(){var s={};window.localStorage=window.sessionStorage={\n"
        "getItem:function(k){return s.hasOwnProperty('$'+k)?s['$'+k]:null;},\n"
        "setItem:function(k,v){s['$'+k]=String(v);},\n"
        "removeItem:function(k){delete s['$'+k];},\n"
        "clear:function(){s={};}};})();\n"
        "function __el(){return {style:{},children:[],innerHTML:'',textContent:'',value:'',\n"
        "classList:{add:function(){},remove:function(){},toggle:function(){},contains:function(){return false;}},\n"
        "setAttribute:function(k,v){this[k]=v;},getAttribute:function(k){return this[k]||null;},\n"
        "appendChild:function(c){this.children.push(c);return c;},\n"
        "addEventListener:function(){},removeEventListener:function(){}};}\n"
        "document.createElement=__el;\n"
        "document.body=__el();document.documentElement=__el();document.head=__el();\n"
        "document.getElementById=document.querySelector=function(){return null;};\n"
        "document.getElementsByTagName=document.getElementsByClassName=document.querySelectorAll=function(){return [];};\n"
        "document.addEventListener=window.addEventListener;\n";
    if (duk_peval_string(js_ctx, prelude) != 0)
        printf("prelude: %s\n", duk_safe_to_string(js_ctx, -1));
    duk_pop(js_ctx);

    static const char *more =
        "(function(){\n"
        "var A='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';\n"
        "window.btoa=function(s){s=String(s);var o='',i,n;for(i=0;i<s.length;i+=3){\n"
        "n=s.charCodeAt(i)<<16|(s.charCodeAt(i+1)||0)<<8|(s.charCodeAt(i+2)||0);\n"
        "o+=A.charAt(n>>18&63)+A.charAt(n>>12&63)+(i+1<s.length?A.charAt(n>>6&63):'=')+(i+2<s.length?A.charAt(n&63):'=');}return o;};\n"
        "window.atob=function(s){var o='',b=0,c=0,i,v;for(i=0;i<s.length;i++){v=A.indexOf(s.charAt(i));if(v<0)continue;\n"
        "b=(b<<6|v)&0xffffff;c+=6;if(c>=8){c-=8;o+=String.fromCharCode(b>>c&255);}}return o;};\n"
        "if(!window.Promise){\n"
        "var P=window.Promise=function(f){var p=this;p.q=[];p.s=0;var done=false;\n"
        "function set(s,v){p.s=s;p.v=v;p.q.forEach(run);p.q=[];}\n"
        "function rej(e){if(!done){done=true;set(2,e);}}\n"
        "function res(v){if(done)return;done=true;if(v&&typeof v.then=='function'){v.then(function(x){set(1,x);},function(e){set(2,e);});}else set(1,v);}\n"
        "function run(h){setTimeout(function(){var f=p.s==1?h[0]:h[1];\n"
        "if(typeof f!='function'){(p.s==1?h[2]:h[3])(p.v);return;}\n"
        "try{h[2](f(p.v));}catch(e){h[3](e);}});}\n"
        "p.then=function(a,b){return new P(function(x,y){var h=[a,b,x,y];if(p.s)run(h);else p.q.push(h);});};\n"
        "p['catch']=function(b){return p.then(null,b);};\n"
        "try{f(res,rej);}catch(e){rej(e);}};\n"
        "P.resolve=function(v){return new P(function(r){r(v);});};\n"
        "P.reject=function(e){return new P(function(r,j){j(e);});};}\n"
        "window.queueMicrotask=function(f){setTimeout(f);};\n"
        "if(!Object.assign)Object.assign=function(t){for(var i=1;i<arguments.length;i++)for(var k in arguments[i])t[k]=arguments[i][k];return t;};\n"
        "if(!Array.from)Array.from=function(a,f){var r=[],i;for(i=0;a&&i<a.length;i++)r.push(f?f(a[i],i):a[i]);return r;};\n"
        "if(!Array.prototype.includes)Object.defineProperty(Array.prototype,'includes',{value:function(x){return this.indexOf(x)>=0;},writable:true,configurable:true});\n"
        "window.matchMedia=function(){return {matches:false,addListener:function(){},addEventListener:function(){}};};\n"
        "window.getComputedStyle=function(e){return (e&&e.style)||{};};\n"
        "window.Image=function(){this.src='';};\n"
        "window.history={length:1,pushState:function(){},replaceState:function(){},back:function(){},forward:function(){}};\n"
        "window.scrollTo=window.scrollBy=window.focus=window.blur=function(){};\n"
        "})();\n";
    if (duk_peval_string(js_ctx, more) != 0)
        printf("more: %s\n", duk_safe_to_string(js_ctx, -1));
    duk_pop(js_ctx);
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
        {"euro", 0x20AC}, {"trade", 0x2122}, {"larr", 0x2190}, {"rarr", 0x2192},
        {"lsaquo", 0x2039}, {"rsaquo", 0x203A}, {"minus", 0x2212}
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
        /* HTML 4.01 Latin-1 names, in order from code 160 */
        static const char *const lat[96] = {
            "nbsp","iexcl","cent","pound","curren","yen","brvbar","sect","uml","copy","ordf","laquo","not","shy","reg","macr",
            "deg","plusmn","sup2","sup3","acute","micro","para","middot","cedil","sup1","ordm","raquo","frac14","frac12","frac34","iquest",
            "Agrave","Aacute","Acirc","Atilde","Auml","Aring","AElig","Ccedil","Egrave","Eacute","Ecirc","Euml","Igrave","Iacute","Icirc","Iuml",
            "ETH","Ntilde","Ograve","Oacute","Ocirc","Otilde","Ouml","times","Oslash","Ugrave","Uacute","Ucirc","Uuml","Yacute","THORN","szlig",
            "agrave","aacute","acirc","atilde","auml","aring","aelig","ccedil","egrave","eacute","ecirc","euml","igrave","iacute","icirc","iuml",
            "eth","ntilde","ograve","oacute","ocirc","otilde","ouml","divide","oslash","ugrave","uacute","ucirc","uuml","yacute","thorn","yuml"};
        for (unsigned i = 1; i < 96; i++) {
            size_t n = strlen(lat[i]);
            if (!strncmp(q, lat[i], n) && q[n] == ';') { *s = q + n + 1; return 160 + i; }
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
    if (cp == 160) return " ";
    if (cp == 0xAB) return "<<";
    if (cp == 0xBB) return ">>";
    if (cp == 0xB0) return "deg";
    if (cp == 0xB1) return "+/-";
    if (cp == 0xBC) return "1/4";
    if (cp == 0xBD) return "1/2";
    if (cp == 0xBE) return "3/4";
    if (cp == 0x2122) return "(TM)";
    if (cp == 0x2190) return "<-";
    if (cp == 0x2192) return "->";
    if (cp == 0x2039) return "<";
    if (cp == 0x203A) return ">";
    if (cp == 0x2212) return "-";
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

static int new_field(int type, const char *name, const char *value) {
    if (nfields == FIELDS) return -1;
    int f = nfields++;
    memset(&fields[f], 0, sizeof(fields[f]));
    fields[f].type = type;
    fields[f].form = curform;
    snprintf(fields[f].name, sizeof(fields[f].name), "%s", name);
    snprintf(fields[f].value, sizeof(fields[f].value), "%s", value);
    return f;
}

static void word(const char *w);
static void endline(int space);

/* puts a box, button or tick on the page; width is in characters */
static void place(int f, const char *label, int width) {
    if (f < 0 || nlinks >= LINKS) return;
    char t[72];
    snprintf(t, sizeof(t), "%-*.*s", width, width, label);
    snprintf(links[nlinks++], URL, "fld:%d", f);
    int old = color;
    if (col > indent) gap = 1;
    color = LINKC;
    if (lineh < 20) lineh = 20;
    word(t);
    if (lineh < 20) lineh = 20;
    color = old;
    gap = 1;
}

/* a link on its own line: frames and automatic redirects */
static void linkline(const char *label, const char *href) {
    if (nlinks >= LINKS || !href[0]) return;
    endline(0);
    resolve(href, links[nlinks++]);
    color = LINKC;
    word(label);
    color = BLACK;
    endline(0);
}

/* ---- CSS: tag, .class, #id and tag.class selectors ---- */
#define RULES 800
typedef struct { int color, bg, align, deco, size, disp; } Css;   /* -1 = not set */
typedef struct { char tag[12], cls[32], id[32]; Css c; } Rule;
static Rule rules[RULES];
static int nrules;

static const Css NOCSS = {-1, -1, -1, -1, -1, -1};

/* "#abc", "#aabbcc", "rgb(1,2,3)" or a name, as BGR; -1 if unknown */
static int css_rgb(const char *v) {
    static const char *names[] = {"black", "white", "red", "green", "blue", "navy", "maroon", "purple",
                                  "teal", "gray", "grey", "silver", "yellow", "orange", "lime", "aqua"};
    static const int rgb[] = {0, 0xFFFFFF, 0xFF0000, 0x008000, 0x0000FF, 0x000080, 0x800000, 0x800080,
                              0x008080, 0x808080, 0x808080, 0xC0C0C0, 0xFFFF00, 0xFFA500, 0x00FF00, 0x00FFFF};
    int r = -1, g = 0, b = 0, c = -1;
    if (v[0] == '#') {
        int n = strspn(v + 1, "0123456789abcdefABCDEF");
        unsigned x = strtoul(v + 1, NULL, 16);
        if (n == 6) c = x;
        else if (n == 3) c = (x >> 8 & 15) * 0x110000 + (x >> 4 & 15) * 0x1100 + (x & 15) * 0x11;
    } else if (!strncasecmp(v, "rgb", 3)) {
        const char *p = strchr(v, '(');
        if (p && sscanf(p + 1, "%d%*[ ,]%d%*[ ,]%d", &r, &g, &b) == 3) c = (r & 255) << 16 | (g & 255) << 8 | (b & 255);
    } else
        for (int i = 0; i < 16; i++)
            if (!strncasecmp(v, names[i], strlen(names[i])) && !isalpha((unsigned char)v[strlen(names[i])])) c = rgb[i];
    return c < 0 ? -1 : (c & 255) << 16 | (c & 0xFF00) | c >> 16;
}

/* "name: value; name: value" */
static void css_decls(const char *p, const char *end, Css *c) {
    while (p < end) {
        const char *semi = p;
        while (semi < end && *semi != ';') semi++;
        char d[128], *v;
        snprintf(d, sizeof(d), "%.*s", (int)(semi - p), p);
        p = semi + 1;
        if (!(v = strchr(d, ':'))) continue;
        *v++ = 0;
        while (isspace((unsigned char)*v)) v++;
        char *k = d;
        while (isspace((unsigned char)*k)) k++;
        for (int n = strlen(k); n && isspace((unsigned char)k[n - 1]); ) k[--n] = 0;
        if (!strcasecmp(k, "color")) c->color = css_rgb(v);
        else if (!strcasecmp(k, "background") || !strcasecmp(k, "background-color")) c->bg = css_rgb(v);
        else if (!strcasecmp(k, "text-align"))
            c->align = !strncasecmp(v, "center", 6) ? 1 : !strncasecmp(v, "right", 5) ? 2 : 0;
        else if (!strncasecmp(k, "text-decoration", 15))
            c->deco = findi(v, "underline") ? 1 : findi(v, "line-through") ? 2 : findi(v, "none") ? 4 : -1;
        else if (!strcasecmp(k, "display")) c->disp = !strncasecmp(v, "none", 4);
        else if (!strcasecmp(k, "font-size")) {
            double x = atof(v);
            int big = findi(v, "large") || (findi(v, "px") && x >= 20) || (findi(v, "pt") && x >= 15) ||
                      (findi(v, "em") && x >= 1.4) || (strchr(v, '%') && x >= 140);
            c->size = big ? 2 : 1;
        }
    }
}

static void css_merge(Css *to, const Css *from) {
    if (from->color >= 0) to->color = from->color;
    if (from->bg >= 0) to->bg = from->bg;
    if (from->align >= 0) to->align = from->align;
    if (from->deco >= 0) to->deco = from->deco;
    if (from->size >= 0) to->size = from->size;
    if (from->disp >= 0) to->disp = from->disp;
}

/* one selector; anything more complex is ignored rather than guessed */
static void css_rule(const char *p, int len, const Css *c) {
    while (len && isspace((unsigned char)*p)) p++, len--;
    while (len && isspace((unsigned char)p[len - 1])) len--;
    if (!len || nrules == RULES) return;
    Rule r;
    memset(&r, 0, sizeof(r));
    r.c = *c;
    char *out = r.tag;
    int n = 0, max = sizeof(r.tag);
    for (int i = 0; i < len; i++) {
        if (p[i] == '.' && !r.cls[0]) { out = r.cls; n = 0; max = sizeof(r.cls); }
        else if (p[i] == '#' && !r.id[0]) { out = r.id; n = 0; max = sizeof(r.id); }
        else if ((isalnum((unsigned char)p[i]) || p[i] == '-' || p[i] == '_') && n < max - 1) out[n++] = p[i];
        else return;
    }
    rules[nrules++] = r;
}

static void css_parse(const char *p, const char *end) {
    while (p < end) {
        while (p < end && (isspace((unsigned char)*p) || *p == '}')) p++;
        if (end - p > 4 && !strncmp(p, "<!--", 4)) { p += 4; continue; }
        if (end - p > 1 && p[0] == '/' && p[1] == '*') {
            for (p += 2; p < end - 1 && !(p[0] == '*' && p[1] == '/'); p++);
            p += 2;
            continue;
        }
        const char *open = p;
        while (open < end && *open != '{' && !(*p == '@' && *open == ';')) open++;
        if (open >= end) return;
        if (*open == ';') { p = open + 1; continue; }   /* @import, @charset */
        const char *close = open + 1;
        for (int depth = 1; close < end; close++) {
            if (*close == '{') depth++;
            else if (*close == '}' && !--depth) break;
        }
        if (*p != '@') {   /* @media, @font-face and friends are skipped */
            Css c = NOCSS;
            css_decls(open + 1, close, &c);
            for (const char *a = p; a < open; ) {
                const char *b = a;
                while (b < open && *b != ',') b++;
                css_rule(a, b - a, &c);
                a = b + 1;
            }
        }
        p = close + 1;
    }
}

static int has_word(const char *list, const char *w) {
    int n = strlen(w);
    for (const char *p = list; (p = strstr(p, w)); p += n)
        if ((p == list || isspace((unsigned char)p[-1])) && (!p[n] || isspace((unsigned char)p[n]))) return 1;
    return 0;
}

static int attr(const char *t, const char *name, char *out, int max);

/* what the style sheets say about this tag */
static Css css_for(const char *name, const char *tag) {
    Css c = NOCSS;
    if (!opt_css || internal) return c;
    char cls[256] = "", id[64] = "", st[400] = "";
    attr(tag, "class", cls, sizeof(cls));
    attr(tag, "id", id, sizeof(id));
    for (int level = 0; level < 3; level++)   /* tag, then class, then id */
        for (int i = 0; i < nrules; i++) {
            Rule *r = &rules[i];
            if ((r->id[0] ? 2 : r->cls[0] ? 1 : 0) != level) continue;
            if (r->tag[0] && strcasecmp(r->tag, name)) continue;
            if (r->cls[0] && !has_word(cls, r->cls)) continue;
            if (r->id[0] && strcmp(r->id, id)) continue;
            css_merge(&c, &r->c);
        }
    if (attr(tag, "style", st, sizeof(st))) css_decls(st, st + strlen(st), &c);
    return c;
}

/* the matching </name>, or NULL */
static char *closing(char *s, const char *name) {
    int depth = 1, n = strlen(name);
    for (; (s = strchr(s, '<')); s++) {
        int end = s[1] == '/';
        if (strncasecmp(s + 1 + end, name, n) || isalnum((unsigned char)s[1 + end + n])) continue;
        depth += end ? -1 : 1;
        if (!depth) return s;
    }
    return NULL;
}

/* styled elements that are still open */
static struct { char name[12]; int nest, color, acolor, size, align, style; } stk[32];
static int nstk;

static void css_pop(void) {
    nstk--;
    ccolor = stk[nstk].color;
    acolor = stk[nstk].acolor;
    csize = stk[nstk].size;
    palign = stk[nstk].align;
    style = stk[nstk].style;
}

/* buttons that only open a page, e.g. onclick="location.href='x'": get the address */
static int click_url(const char *tag, char *out, int max) {
    char js[512];
    if (!attr(tag, "onclick", js, sizeof(js))) return 0;
    char *p = findi(js, "location");
    if (!p) p = findi(js, "window.open");
    if (!p) return 0;
    p = strpbrk(p, "'\"");
    if (!p) return 0;
    char q = *p++, *e = strchr(p, q);
    if (!e || e == p) return 0;
    *e = 0;
    snprintf(out, max, "%s", p);
    return 1;
}

static void render(char *s) {
    u32 fontc = 0;
    center = palign = linestart = indent = style = 0;
    int dd = 0;
    char base[URL] = "";
    char w[72], tag[1024], name[12], val[URL], abs_url[URL];
    int n = 0, pre = 0, link = 0, bold = 0, head = 0, depth = 0, cell = 0;
    int list[8] = {0};   /* 0 = bullets, else next number */
    clear_media();
    if (!keep_css) nrules = 0;
    keep_css = 0;
    nstk = csize = 0;
    ccolor = acolor = -1;
    pagebg = 0xFFFFFF;
    nfields = nforms = optlen = 0;
    curform = editf = -1;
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
                    if (e - s < 64 * 1024) js_eval(s);   /* skip huge scripts */
                    *e = saved;
                }
                s = e;
            } else if (!close && in(name, " style svg template ")) {
                if (t && tag[t - 1] == '/') continue;
                char end[16];
                snprintf(end, sizeof(end), "</%s", name);
                char *e = findi(s, end);
                if (!e) break;
                char media[40] = "";
                attr(tag, "media", media, sizeof(media));
                if (opt_css && !internal && !strcmp(name, "style") && !findi(media, "print")) css_parse(s, e);
                s = e;
            } else if (!close && !strcmp(name, "title")) {
                char *e = findi(s, "</title");
                if (e) s = e;
            } else if (name[0] == 'h' && name[1] >= '1' && name[1] <= '6' && !name[2]) {
                endline(1);
                head = !close;
                char al[8] = "";
                if (!close) attr(tag, "align", al, sizeof(al));
                palign = !strcasecmp(al, "center") ? 1 : !strcasecmp(al, "right") ? 2 : 0;
            } else if (!strcmp(name, "a")) {
                link = 0;
                if (!close && nlinks < LINKS && attr(tag, "href", val, URL) && val[0] != '#'
                    && strncasecmp(val, "javascript:", 11) && strncasecmp(val, "mailto:", 7)) {
                    val[strcspn(val, "#")] = 0;
                    if (internal && (!strncmp(val, "set:", 4) || !strncmp(val, "usb:", 4) || !strncmp(val, "dlo:", 4))) snprintf(links[nlinks++], URL, "%s", val);
                    else if (base[0] && !strstr(val, "://")) {
                        static char keep[URL];
                        strcpy(keep, cur); strcpy(cur, base);
                        resolve(val, links[nlinks++]);
                        strcpy(cur, keep);
                    } else resolve(val, links[nlinks++]);
                    link = 1;
                }
            } else if (!strcmp(name, "base")) {
                if (attr(tag, "href", val, URL)) resolve(val, base);
            } else if (!close && (!strcmp(name, "frame") || !strcmp(name, "iframe"))) {
                char label[60] = "page";
                attr(tag, "name", label, sizeof(label) - 10);
                char line[70];
                snprintf(line, sizeof(line), "[Frame: %s]", label);
                if (attr(tag, "src", val, URL) && strncmp(val, "about:", 6)) linkline(line, val);
                if (name[0] == 'i' && !(t && tag[t - 1] == '/')) {
                    char *e = findi(s, "</iframe");
                    if (e) s = e;
                }
            } else if (!close && !strcmp(name, "meta")) {
                char eq[16] = "";
                attr(tag, "http-equiv", eq, sizeof(eq));
                if (!strcasecmp(eq, "refresh") && attr(tag, "content", val, URL)) {
                    char *u = findi(val, "url=");
                    if (u) {
                        u += 4;
                        if (*u == '\'' || *u == '"') u++;
                        u[strcspn(u, "'\"")] = 0;
                        linkline("[This page redirects: click here]", u);
                    }
                }
            } else if (!close && !strcmp(name, "area")) {
                char label[64] = "[map link]";
                attr(tag, "alt", label, sizeof(label));
                if (attr(tag, "href", val, URL)) linkline(label, val);
            } else if (!close && !strcmp(name, "select")) {
                char field[64] = "";
                attr(tag, "name", field, sizeof(field));
                char *e = findi(s, "</select");
                if (!e) break;
                char saved = *e;
                *e = 0;
                int f = new_field(F_SELECT, field, ""), width = 6;
                if (f >= 0) fields[f].opt = optlen;
                for (char *o = s; f >= 0 && (o = findi(o, "<option")); o += 7) {
                    char *gt = strchr(o, '>');
                    if (!gt) break;
                    char ot[256], d[2], label[41], v[128];
                    snprintf(ot, sizeof(ot), "%.*s", (int)(gt - o - 1), o + 1);
                    int k = 0;
                    for (const char *q = gt + 1; *q && *q != '<' && k < 40; ) {
                        unsigned c = decode(&q);
                        for (const char *r = ascii(c < 32 ? ' ' : c); *r && k < 40; r++) label[k++] = *r;
                    }
                    while (k && label[k - 1] == ' ') k--;
                    label[k] = 0;
                    if (!attr(ot, "value", v, sizeof(v))) snprintf(v, sizeof(v), "%s", label);
                    if (optlen + k + strlen(v) + 2 > sizeof(optpool)) break;
                    if (attr(ot, "selected", d, sizeof(d))) fields[f].sel = fields[f].nopt;
                    if (!fields[f].nopt || fields[f].sel == fields[f].nopt) snprintf(fields[f].value, 512, "%s", v);
                    strcpy(optpool + optlen, label);
                    optlen += k + 1;
                    strcpy(optpool + optlen, v);
                    optlen += strlen(v) + 1;
                    fields[f].nopt++;
                    if (k + 3 > width) width = k + 3;
                }
                *e = saved;
                s = e;
                place(f, "", width);
            } else if (!close && !strcmp(name, "textarea")) {
                char fname[64] = "", v[512] = "";
                attr(tag, "name", fname, sizeof(fname));
                char *e = findi(s, "</textarea");
                if (!e) break;
                int k = 0;
                for (const char *q = s; q < e && k < 500; ) {
                    unsigned c = decode(&q);
                    for (const char *r = ascii(c < 32 ? ' ' : c); *r && k < 500; r++) v[k++] = *r;
                }
                v[k] = 0;
                s = e;
                endline(0);
                place(new_field(F_AREA, fname, v), "", 60);
                endline(0);
            } else if (!strcmp(name, "q")) {
                word("\"");
            } else if (in(name, " u ins ")) {
                style = close ? style & ~1 : style | 1;
            } else if (in(name, " s strike del ")) {
                style = close ? style & ~2 : style | 2;
            } else if (!strcmp(name, "sup")) {
                if (!close) word("^");
            } else if (!strcmp(name, "blockquote")) {
                endline(1);
                set_indent(close ? -32 : 32);
            } else if (!strcmp(name, "dl")) {
                endline(1);
                if (close && dd) { set_indent(-32); dd = 0; }
            } else if (!strcmp(name, "dt")) {
                endline(0);
                if (dd) { set_indent(-32); dd = 0; }
                bold = !close;
            } else if (!strcmp(name, "dd")) {
                endline(0);
                if (!close && !dd) { set_indent(32); dd = 1; }
                else if (close && dd) { set_indent(-32); dd = 0; }
            } else if (!strcmp(name, "center")) {
                endline(0);
                center = !close;
            } else if (!strcmp(name, "font")) {
                char v[16] = "";
                if (!close) attr(tag, "color", v, sizeof(v));
                fontc = html_color(v);
            } else if (!strcmp(name, "form")) {
                endline(1);
                curform = -1;
                if (!close && nforms < FORMS) {
                    curform = nforms++;
                    forms[curform].post = attr(tag, "method", val, 8) && !strcasecmp(val, "post");
                    forms[curform].multi = attr(tag, "enctype", val, 40) && findi(val, "multipart");
                    if (attr(tag, "action", val, URL) && val[0]) resolve(val, forms[curform].action);
                    else snprintf(forms[curform].action, URL, "%s", cur);
                }
            } else if (!close && !strcmp(name, "input")) {
                char type[16] = "text", fname[64] = "", v[512] = "", d[2];
                attr(tag, "type", type, sizeof(type));
                attr(tag, "name", fname, sizeof(fname));
                int has = attr(tag, "value", v, sizeof(v));
                for (char *q = type; *q; q++) *q = tolower((unsigned char)*q);
                if (!strcmp(type, "hidden")) new_field(F_HIDDEN, fname, v);
                else if (!strcmp(type, "checkbox") || !strcmp(type, "radio")) {
                    int f = new_field(type[0] == 'c' ? F_CHECK : F_RADIO, fname, has ? v : "on");
                    if (f >= 0) fields[f].on = attr(tag, "checked", d, sizeof(d));
                    place(f, "", 3);
                } else if (!strcmp(type, "button") && click_url(tag, val, URL)) {
                    linkline(has && v[0] ? v : "Button", val);
                } else if (!strcmp(type, "submit") || !strcmp(type, "image") || !strcmp(type, "button")) {
                    char label[40];
                    snprintf(label, sizeof(label), " %.30s ", has && v[0] ? v : "OK");
                    int f = new_field(F_SUBMIT, fname, v);
                    /* a plain button belongs to the page's script, not to the form */
                    if (f >= 0 && !strcmp(type, "button")) fields[f].form = -1;
                    place(f, label, strlen(label));
                } else if (!strcmp(type, "file"))
                    place(new_field(F_FILE, fname, ""), "", 30);
                else if (strcmp(type, "reset"))
                    place(new_field(!strcmp(type, "password") ? F_PASS : F_TEXT, fname, v), "", 34);
            } else if (!close && !strcmp(name, "button")) {
                char fname[64] = "", v[128] = "", type[16] = "submit", label[40] = " ";
                attr(tag, "name", fname, sizeof(fname));
                attr(tag, "value", v, sizeof(v));
                attr(tag, "type", type, sizeof(type));
                char *e = findi(s, "</button");
                if (!e) break;
                int k = 1, inside = 0;
                for (const char *q = s; q < e && k < 30; ) {
                    if (*q == '<') inside = 1;
                    if (*q == '>') { inside = 0; q++; continue; }
                    if (inside) { q++; continue; }
                    unsigned c = decode(&q);
                    for (const char *r = ascii(c < 32 ? ' ' : c); *r && k < 30; r++) label[k++] = *r;
                }
                if (k == 1) { label[k++] = 'O'; label[k++] = 'K'; }
                label[k++] = ' ';
                label[k] = 0;
                s = e;
                if (click_url(tag, val, URL)) linkline(label, val);
                else {
                    int f = new_field(F_SUBMIT, fname, v);
                    if (f >= 0 && strcasecmp(type, "submit")) fields[f].form = -1;
                    place(f, label, k);
                }
            } else if (!close && in(name, " video audio source ")) {
                /* HTML5 media: a link to play or save it */
                if (attr(tag, "src", val, URL) && val[0] && strncmp(val, "data:", 5) && strncmp(val, "blob:", 5))
                    linkline(name[0] == 'a' ? "[Audio: open]" : "[Video / media: open]", val);
                if (opt_img && name[0] == 'v' && attr(tag, "poster", val, URL)) {
                    resolve(val, abs_url);
                    int slot = add_image_slot(abs_url);
                    if (slot) {
                        endline(0);
                        Item *it = add();
                        if (it) { it->img = slot; it->link = 0; }
                        lineh = IH + 4;
                        blank = 0;
                        newline();
                    }
                }
            } else if (!strcmp(name, "img")) {
                /* lazy-loaded thumbnails keep the real address in data-src */
                if (opt_img && (attr(tag, "data-src", val, URL) || attr(tag, "poster", val, URL) ||
                     attr(tag, "src", val, URL)) && strncmp(val, "data:", 5) && 1) {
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
                if (col > indent) newline();
                else if (!blank) { newline(); blank = 1; }
                gap = 0;
            } else if (!strcmp(name, "hr")) {
                endline(0);
                word("----------------------------------------------------------------------------");
                endline(0);
            } else if (in(name, " ul ol menu dir ")) {
                endline(!depth);
                if (close) {
                    if (depth) { depth--; if (depth < 7) set_indent(-16); }
                } else if (depth < 7) {
                    int start = attr(tag, "start", val, 8) ? atoi(val) : 1;
                    list[++depth] = name[0] == 'o' ? (start > 0 ? start : 1) : 0;
                    set_indent(16);
                }
            } else if (!strcmp(name, "li")) {
                if (!close) {
                    endline(0);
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
            } else if (in(name, " p table form fieldset ")) {
                endline(1);
                if (name[0] == 'p') {
                    char al[8] = "";
                    if (!close) attr(tag, "align", al, sizeof(al));
                    palign = !strcasecmp(al, "center") ? 1 : !strcasecmp(al, "right") ? 2 : 0;
                }
            } else if (in(name, " div section article header footer nav main aside caption figure figcaption legend address details summary dialog ")) {
                endline(0);
            }
            int isvoid = in(name, " br hr img input meta link base area frame ") || (t && tag[t - 1] == '/');
            if (close) {
                if (nstk && !strcmp(stk[nstk - 1].name, name) && !--stk[nstk - 1].nest) css_pop();
            } else {
                /* <p>, <li> and cells often have no closing tag */
                if (nstk && !strcmp(stk[nstk - 1].name, name)) {
                    if (in(name, " p li tr td th dt dd ")) css_pop();
                    else if (!isvoid) stk[nstk - 1].nest++;
                }
                Css c = css_for(name, tag);
                int root = !strcmp(name, "body") || !strcmp(name, "html");
                if (root && c.bg >= 0) pagebg = c.bg;
                /* "display: none" is ignored on purpose, so hidden menus and buttons show */
                int any = c.color >= 0 || c.size >= 0 || c.align >= 0 || c.deco >= 0;
                int nested = nstk && !strcmp(stk[nstk - 1].name, name) && !in(name, " p li tr td th dt dd ");
                if (any && !isvoid && nstk < 32) {
                    if (nested) stk[nstk - 1].nest--;
                    strcpy(stk[nstk].name, name);
                    stk[nstk].nest = 1;
                    stk[nstk].color = ccolor;
                    stk[nstk].acolor = acolor;
                    stk[nstk].size = csize;
                    stk[nstk].align = palign;
                    stk[nstk].style = style;
                    nstk++;
                    if (c.color >= 0) {
                        if (!strcmp(name, "a")) acolor = c.color;
                        else ccolor = c.color;
                    }
                    if (c.size >= 0) csize = c.size;
                    if (c.align >= 0) palign = c.align;
                    if (c.deco >= 0) style = c.deco;
                }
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

static char from[URL];   /* the page a form was sent from */
static int partial;   /* the last reply was cut off, even after retrying */

static int has_ext(const char *u, const char *list) {
    const char *dot = strrchr(u, '.');
    char k[12];
    if (!dot || strlen(dot + 1) > 8) return 0;
    snprintf(k, sizeof(k), " %s ", dot + 1);
    for (char *p = k; *p; p++) *p = tolower((unsigned char)*p);
    return strstr(list, k) != NULL;
}

/* a file from the USB drive, read into the page buffer; text files become HTML */
static char *local(void) {
    FILE *f = fopen(cur, "rb");
    if (!f) { status("Cannot open that file"); return NULL; }
    int text = has_ext(cur, " txt log ini cfg c h "), len = 0, c;
    if (text) {
        len = snprintf(page, PAGE_MAX, "<pre>");
        while (len < PAGE_MAX - 8 && (c = fgetc(f)) != EOF) {
            if (c == '<') len += snprintf(page + len, 8, "&lt;");
            else if (c == '&') len += snprintf(page + len, 8, "&amp;");
            else if (c) page[len++] = c;
        }
    } else len = fread(page, 1, PAGE_MAX, f);
    partial = !feof(f);
    fclose(f);
    page[len] = 0;
    blen = len;
    return page;
}

/* returns body, or NULL after printing why */
static char *fetch(void) {
    int retries = 0;
    partial = 0;
    if (!strncmp(cur, "mass:", 5)) return local();
    static char data[4096];   /* POST body, empty for an ordinary request */
    strcpy(data, postbody);
    postbody[0] = 0;
    static char *raw;        /* upload being sent */
    free(raw);
    raw = postraw;
    postraw = NULL;
    int rawlen = raw ? postrawlen : 0;
    for (int hop = 0; hop < 10; hop++) {
        if (check_stop()) return NULL;
        char host[256], req[8192], extra[2600] = "", jarline[1500];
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
        /* try every address of the site, three rounds, before giving up */
        s = -1;
        char ip[24] = "?";
        for (int t = 0; t < 3 && s < 0 && !check_stop(); t++) {
            for (int k = 0; k < 8 && he->h_addr_list[k]; k++) {
                unsigned char *u = (unsigned char *)he->h_addr_list[k];
                memcpy(&a.sin_addr, u, 4);
                snprintf(ip, sizeof(ip), "%d.%d.%d.%d", u[0], u[1], u[2], u[3]);
                s = socket(AF_INET, SOCK_STREAM, 0);
                if (s < 0) break;
                if (connect(s, (struct sockaddr *)&a, sizeof(a)) >= 0) break;
                disconnect(s);
                s = -1;
            }
            if (s < 0) sleep(1);
        }
        if (s < 0) {
            status("Connection failed: %s port %d", ip, port);
            return NULL;
        }
        get_cookies(cur, jarline, sizeof(jarline), 0);
        if (jarline[0]) snprintf(extra, sizeof(extra), "Cookie: %s\r\n", jarline);
        if (data[0]) snprintf(extra + strlen(extra), sizeof(extra) - strlen(extra), "Content-Type: application/x-www-form-urlencoded\r\n"
                              "Content-Length: %d\r\n", (int)strlen(data));
        if (data[0] && from[0]) snprintf(extra + strlen(extra), sizeof(extra) - strlen(extra), "Referer: %s\r\n", from);
        if (rawlen) snprintf(extra + strlen(extra), sizeof(extra) - strlen(extra),
                             "Content-Type: multipart/form-data; boundary=ps2form7d81\r\nContent-Length: %d\r\nReferer: %s\r\n",
                             rawlen, from);
        n = snprintf(req, sizeof(req), "%s %s HTTP/1.0\r\nHost: %s\r\nUser-Agent: %s\r\n"
                     "Accept: text/html,image/webp,*/*\r\nAccept-Encoding: identity\r\nConnection: close\r\n%s\r\n%s", data[0] || rawlen ? "POST" : "GET", path, host,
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
            for (int at = 0, w; at < rawlen && !check_stop(); at += w)
                if ((w = wolfSSL_write(ssl, raw + at, rawlen - at > 8192 ? 8192 : rawlen - at)) <= 0) break;
            while (len < PAGE_MAX && !check_stop() && (n = wolfSSL_read(ssl, page + len, PAGE_MAX - len)) > 0) len += n;
            wolfSSL_free(ssl);
        } else {
            send(s, req, n, 0);
            for (int at = 0, w; at < rawlen && !check_stop(); at += w)
                if ((w = send(s, raw + at, rawlen - at > 8192 ? 8192 : rawlen - at, 0)) <= 0) break;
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
            if (cut && len < PAGE_MAX && retries < 2 && !data[0] && !rawlen) { retries++; hop--; continue; }
            partial = cut || len >= PAGE_MAX;
            return body;
        }
        char to[URL], next[URL];
        for (loc += 11; *loc == ' '; loc++);
        snprintf(to, URL, "%.*s", (int)strcspn(loc, "\r\n"), loc);
        resolve(to, next);
        strcpy(cur, next);
        data[0] = 0;   /* follow redirects with an ordinary request */
        rawlen = 0;
    }
    status("Too many redirects");
    return NULL;
}

/* words instead of an address: search with FrogFind (plain HTTP) */
static void search(const char *q) {
    int n = snprintf(cur, URL, "https://lite.duckduckgo.com/lite/?q=");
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

/* counts the pictures inside a GIF without decoding them */
static int gif_frames(const unsigned char *d, int len) {
    int i = 13, n = 0;
    if (len < 14) return 0;
    if (d[10] & 0x80) i += 3 << ((d[10] & 7) + 1);
    while (i < len) {
        int tag = d[i++];
        if (tag == 0x2C) {                      /* a picture */
            if (i + 9 > len) break;
            int f = d[i + 8];
            i += 9;
            if (f & 0x80) i += 3 << ((f & 7) + 1);
            i++;
            n++;
        } else if (tag == 0x21) i++;            /* extension */
        else break;
        while (i < len && d[i]) i += d[i] + 1;  /* skip the data blocks */
        i++;
    }
    return n;
}

/* RGBA to screen pixels; transparent parts show the white page */
static void scale_rgba(u32 *dst, int tw, int th, const unsigned char *p, int w, int h) {
    for (int j = 0; j < th; j++)
        for (int k = 0; k < tw; k++) {
            const unsigned char *s = p + ((j * h / th) * w + k * w / tw) * 4;
            unsigned a = s[3], bg = 255 * (255 - a);
            dst[j * tw + k] = (s[0] * a + bg) / 255 | (s[1] * a + bg) / 255 << 8 |
                              (s[2] * a + bg) / 255 << 16;
        }
}

/* decodes all frames of picture i; does nothing if they would not fit in RAM */
static void animate(int i, const unsigned char *b, int len, int *used) {
    int w, h, c, z = 0, *delay = NULL;
    int frames = gif_frames(b, len), tw = thumbs[i][0], th = thumbs[i][1];
    if (nanims == ANIMS || frames < 2 || !stbi_info_from_memory(b, len, &w, &h, &c)) return;
    if ((long long)w * h * 4 * (frames + 2) > 8 * 1024 * 1024) return;
    if (*used + (long long)tw * th * 4 * frames > IMG_RAM) return;
    unsigned char *p = stbi_load_gif_from_memory(b, len, &delay, &w, &h, &z, &c, 4);
    u32 *px = p && delay && z > 1 ? malloc((size_t)tw * th * 4 * z) : NULL;
    if (!px) { if (p) stbi_image_free(p); free(delay); return; }
    for (int f = 0; f < z; f++) scale_rgba(px + (size_t)f * tw * th, tw, th, p + (size_t)f * w * h * 4, w, h);
    stbi_image_free(p);
    *used += tw * th * 4 * z;
    anims[nanims].img = i;
    anims[nanims].n = z;
    anims[nanims].cur = 0;
    anims[nanims].delay = delay;
    anims[nanims].px = px;
    anims[nanims].next = 0;
    nanims++;
}

/* moves visible GIFs to their next frame; returns 1 if the screen changed */
static int tick(void) {
    int changed = 0;
    clock_t now = clock();
    for (int a = 0; a < nanims; a++) {
        int i = anims[a].img, seen = 0;
        if (now < anims[a].next) continue;
        for (int m = 0; m < nitems && !seen; m++) {
            int y = TOP + items[m].y - scroll;
            seen = items[m].img == i + 1 && y < BOT && y + (int)thumbs[i][1] > TOP;
        }
        if (!seen) continue;
        anims[a].cur = (anims[a].cur + 1) % anims[a].n;
        int size = thumbs[i][0] * thumbs[i][1], ms = anims[a].delay[anims[a].cur];
        memcpy(&thumbs[i][2], anims[a].px + (size_t)anims[a].cur * size, size * 4);
        anims[a].next = now + (clock_t)((ms < 20 ? 100 : ms) * (CLOCKS_PER_SEC / 1000.0));
        changed = 1;
    }
    return changed;
}

#define FILES 300
static char files[FILES][256];
static char isdir[FILES];
static int nfiles;

/* the page listing one folder of the USB drive; cur is "usb:mass:/..." */
static void usb_page(void) {
    static char html[FILES * 420 + 1024];
    char dir[URL], full[URL];
    snprintf(dir, URL, "%s", cur + 4);
    int n = snprintf(html, sizeof(html), "<h2>USB files</h2><p>");
    for (const char *p = dir; *p && n < 900; p++)
        n += snprintf(html + n, 8, *p == '<' ? "&lt;" : *p == '&' ? "&amp;" : "%c", *p);
    n += snprintf(html + n, 64, "</p>");
    nfiles = 0;
    DIR *d = opendir(dir);
    struct dirent *e;
    while (d && nfiles < FILES && (e = readdir(d))) {
        if (e->d_name[0] == '.') continue;
        struct stat st;
        snprintf(full, URL, "%s%s", dir, e->d_name);
        if (strlen(full) >= sizeof(files[0]) - 1) continue;
        strcpy(files[nfiles], full);
        isdir[nfiles] = !stat(full, &st) && S_ISDIR(st.st_mode);
        n += snprintf(html + n, 32, "<a href=usb:%d>", nfiles);
        for (const char *p = e->d_name; *p; p++)
            n += snprintf(html + n, 8, *p == '<' ? "&lt;" : *p == '&' ? "&amp;" : "%c", *p);
        n += snprintf(html + n, 16, "%s</a><br>", isdir[nfiles] ? "/" : "");
        nfiles++;
    }
    if (d) closedir(d);
    else snprintf(html + n, 64, "<p>No USB drive found. Plug it in and press F11.</p>");
    scroll = 0;
    internal = 1;
    render(html);
    internal = 0;
    status(d ? "%d items" : "No USB drive", nfiles);
}

/* ---- downloads, saved in mass:/Downloads ---- */
#define DLS 30
static struct { char name[64], path[96], note[48]; int size, ok; } dls[DLS];
static int ndls;

/* value of one header of the last reply */
static void header(const char *name, char *out, int max) {
    char key[40];
    out[0] = 0;
    snprintf(key, sizeof(key), "\r\n%s:", name);
    char *p = findi(page, key);
    if (!p) return;
    for (p += strlen(key); *p == ' '; p++);
    snprintf(out, max, "%.*s", (int)strcspn(p, "\r\n"), p);
}

/* a sensible file name: what the server says, else the address, with the right ending */
static void file_name(const char *url, const char *disp, const char *type, char *out) {
    static const char *types[][2] = {{"text/html", "htm"}, {"text/plain", "txt"}, {"image/jpeg", "jpg"},
        {"image/png", "png"}, {"image/gif", "gif"}, {"image/webp", "webp"}, {"audio/mpeg", "mp3"},
        {"audio/mp3", "mp3"}, {"audio/wav", "wav"}, {"audio/x-wav", "wav"}, {"audio/ogg", "ogg"},
        {"audio/flac", "flac"}, {"application/zip", "zip"}, {"video/mpeg", "mpg"}};
    const char *p, *end;
    char *f = strstr(disp, "filename=");
    if (f) {
        p = f + 9;
        if (*p == '"') p++;
        end = p + strcspn(p, "\";");
    } else {
        const char *h = strstr(url, "://");
        h = h ? h + 3 : url;
        end = h + strcspn(h, "?#");
        for (p = end; p > h && p[-1] != '/'; p--);
        if (p == h) p = end;   /* only a site name */
    }
    int n = 0;
    for (; p < end && n < 50; p++)
        out[n++] = isalnum((unsigned char)*p) || strchr("._-", *p) ? *p : '_';
    out[n] = 0;
    if (!n || out[0] == '.') strcpy(out, "file");
    for (unsigned i = 0; i < sizeof(types) / sizeof(types[0]); i++) {
        if (strncasecmp(type, types[i][0], strlen(types[i][0]))) continue;
        char *dot = strrchr(out, '.');
        if (dot && (!strcasecmp(dot + 1, types[i][1]) || (!strcmp(types[i][1], "jpg") && !strcasecmp(dot, ".jpeg")))) break;
        if (dot && (!strcasecmp(dot, ".php") || !strcasecmp(dot, ".asp") || !strcasecmp(dot, ".aspx") ||
                    !strcasecmp(dot, ".cgi") || !strcasecmp(dot, ".html"))) *dot = 0;
        snprintf(out + strlen(out), 8, ".%s", types[i][1]);
        break;
    }
}

/* writes the reply just fetched to the USB drive and notes the result */
static void save_reply(const char *body) {
    char type[80], disp[200], name[64];
    header("Content-Type", type, sizeof(type));
    header("Content-Disposition", disp, sizeof(disp));
    file_name(cur, disp, type, name);
    if (ndls == DLS) { memmove(dls, dls + 1, sizeof(dls[0]) * (DLS - 1)); ndls--; }
    int k = ndls++;
    memset(&dls[k], 0, sizeof(dls[k]));
    snprintf(dls[k].name, sizeof(dls[k].name), "%s", name);
    if (strncmp(page + 9, "200", 3)) { snprintf(dls[k].note, 48, "server said %.3s", page + 9); return; }
    if (partial) { strcpy(dls[k].note, "incomplete or over 8 MB"); return; }
    mkdir("mass:/Downloads", 0777);
    /* never overwrite an older download */
    for (int i = 1; i < 100; i++) {
        if (i == 1) snprintf(dls[k].path, 96, "mass:/Downloads/%s", name);
        else snprintf(dls[k].path, 96, "mass:/Downloads/%d_%s", i, name);
        FILE *old = fopen(dls[k].path, "rb");
        if (!old) break;
        fclose(old);
    }
    FILE *f = fopen(dls[k].path, "wb");
    if (!f) { strcpy(dls[k].note, "cannot write: check the USB drive"); return; }
    int ok = fwrite(body, 1, blen, f) == (size_t)blen;
    if (fclose(f)) ok = 0;
    dls[k].size = blen;
    dls[k].ok = ok;
    if (!ok) strcpy(dls[k].note, "write failed: is the drive full?");
}

static void dl_page(void) {
    static char html[DLS * 300 + 600];
    int n = snprintf(html, sizeof(html), "<h2>Downloads</h2>");
    if (!ndls) n += snprintf(html + n, 64, "<p>Nothing downloaded yet.</p>");
    for (int i = ndls - 1; i >= 0; i--) {   /* newest first */
        if (dls[i].ok)
            n += snprintf(html + n, 280, "<p>%s - %d KB - saved<br><a href=dlo:%d>Open</a></p>",
                          dls[i].name, (dls[i].size + 1023) / 1024, i);
        else n += snprintf(html + n, 280, "<p>%s - FAILED: %s</p>", dls[i].name, dls[i].note);
    }
    snprintf(html + n, sizeof(html) - n, "<p><a href=set:folder>Open Downloads folder</a></p>");
    scroll = 0;
    internal = 1;
    render(html);
    internal = 0;
    status("Downloads are in mass:/Downloads");
}

static void load(void) {
    static char old[URL];
    stop_loading = 0;
    if (!strncmp(cur, "usb:", 4)) { usb_page(); return; }
    if (!strncmp(cur, "dl:", 3)) { dl_page(); return; }
    if (!strncmp(cur, "mass:", 5) && has_ext(cur, " png jpg jpeg gif bmp webp ")) {
        /* a picture: make a page that shows it */
        static char pic[URL * 6];
        int n = snprintf(pic, sizeof(pic), "<img src=\"");
        for (const char *p = cur; *p && n < (int)sizeof(pic) - 16; p++)
            n += snprintf(pic + n, 8, *p == '&' ? "&amp;" : "%c", *p);
        snprintf(pic + n, 8, "\">");
        snprintf(page, PAGE_MAX, "%s", pic);
    }
    char *body = !strncmp(cur, "mass:", 5) && has_ext(cur, " png jpg jpeg gif bmp webp ") ? page : fetch();
    if (!body) {
        if (stop_loading) status("Stopped");
        return;
    }
    /* not a web page: download it, like a normal browser */
    if (!strncmp(cur, "http", 4)) {
        char type[80], disp[200];
        header("Content-Type", type, sizeof(type));
        header("Content-Disposition", disp, sizeof(disp));
        if (!strncasecmp(disp, "attachment", 10) ||
            (type[0] && strncasecmp(type, "text/", 5) && !findi(type, "xml") && !findi(type, "json"))) {
            save_reply(body);
            strcpy(cur, "dl:");
            dl_page();
            return;
        }
    }
    scroll = 0;
    strcpy(old, cur);
    char *copy = opt_css ? strdup(body) : NULL;
    if (copy) {
        static char sheet[4][URL];
        int ns = 0;
        for (char *l = copy; ns < 4 && (l = findi(l, "<link")); l += 5) {
            char tg[1024], rel[32] = "", media[40] = "", href[URL];
            snprintf(tg, sizeof(tg), "%.*s", (int)strcspn(l + 1, ">"), l + 1);
            attr(tg, "rel", rel, sizeof(rel));
            attr(tg, "media", media, sizeof(media));
            if (strcasecmp(rel, "stylesheet") || findi(media, "print") || !attr(tg, "href", href, URL)) continue;
            resolve(href, sheet[ns++]);
        }
        nrules = 0;
        for (int i = 0; i < ns && !stop_loading; i++) {
            strcpy(cur, sheet[i]);
            status("Style %d/%d... (F9 stop)", i + 1, ns);
            char *css = fetch();
            strcpy(cur, old);
            if (css && blen < 512 * 1024 && !strncmp(page + 9, "200", 3)) css_parse(css, css + blen);
        }
        stop_loading = 0;
        keep_css = 1;
        render(copy);
        free(copy);
    } else if (!opt_css) render(body);
    else { status("Not enough memory"); return; }
    present();
    for (int i = 0; opt_js && i < nscripts; i++) {
        if (check_stop()) { status("Stopped"); return; }
        strcpy(cur, ext_scripts[i]);
        status("Script %d/%d... (F9 stop)", i + 1, nscripts);
        char *js_body = fetch();
        strcpy(cur, old);
        if (stop_loading) { status("Stopped"); return; }
        if (js_body && blen < 256 * 1024) js_eval(js_body);
    }
    js_eval("__run();");   /* timers and 'page loaded' handlers */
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
        /* a photo opened from USB is alone on screen, so it may be bigger */
        if ((long long)w * h > (strncmp(old, "mass:", 5) ? 1200000 : 2100000)) { skipped++; continue; }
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
        scale_rgba(pic + 2, tw, th, p, w, h);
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
        if (blen > 6 && !memcmp(b, "GIF8", 4)) animate(i, b, blen, &used);
        present();
    }
    if (skipped) status("Done. %d pictures skipped (not enough RAM)", skipped);
    else status(stop_loading ? "Stopped" : "Done");
}

static int is_audio(const char *u) {
    static const char *ext[] = {"mp3","mp2","wav","aif","aiff","au","snd","ogg","flac","raw","pcm"};
    char path[URL];
    snprintf(path, URL, "%.*s", (int)(strncmp(u, "mass:", 5) ? strcspn(u, "?#") : strlen(u)), u);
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
    int raw = findi(cur, ".raw") || findi(cur, ".pcm");
    unsigned char *d, *own = NULL;
    int left = 0, n;
    if (!strncmp(cur, "mass:", 5)) {
        FILE *f = fopen(url, "rb");
        long size = 0;
        if (f && !fseek(f, 0, SEEK_END)) size = ftell(f);
        if (size > 0 && size <= 12 * 1024 * 1024) own = malloc(size);
        if (own) {
            status("Reading file...");
            fseek(f, 0, SEEK_SET);
            left = fread(own, 1, size, f);
        }
        if (f) fclose(f);
        strcpy(cur, old);
        if (!own) { status("Cannot read it (limit 12 MB)"); return; }
        d = own;
    } else {
        d = (unsigned char *)fetch();
        strcpy(cur, old);
        if (!d) return;
        left = blen;
    }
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
    free(own);
    status(afmt.freq ? "Stopped playing" : "Cannot play this file");
}

static int vtop, vbottom;   /* screen rows the picture covers */

/* one decoded frame, stretched to the screen; each source dot is converted once */
static void show_frame(const plm_frame_t *f) {
    static short ly[256], rv[256], gu[256], gv[256], bu[256];
    static unsigned char cl[1024];
    static u32 row[1024];
    static int xmap[W], ready;
    if (!ready) {
        for (int i = 0; i < 256; i++) {
            ly[i] = (298 * (i - 16)) >> 8;
            rv[i] = (409 * (i - 128)) >> 8;
            gu[i] = (100 * (i - 128)) >> 8;
            gv[i] = (208 * (i - 128)) >> 8;
            bu[i] = (516 * (i - 128)) >> 8;
        }
        for (int i = 0; i < 1024; i++) cl[i] = i < 384 ? 0 : i > 639 ? 255 : i - 384;
        ready = 1;
    }
    int w = f->width, h = f->height;
    if (w < 2 || w > 1024 || h < 2) return;
    int dw = W, dh = H * 4 * h / (3 * w);   /* the TV shows 640x448 as 4:3 */
    if (dh > H) { dh = H; dw = W * 3 * w / (4 * h); if (dw > W) dw = W; }
    int left = (W - dw) / 2, top = (H - dh) / 2, last = -1;
    for (int x = 0; x < dw; x++) xmap[x] = x * w / dw;
    vtop = top;
    vbottom = top + dh;
    for (int j = 0; j < dh; j++) {
        int sy = j * h / dh;
        u32 *out = &fb[(top + j) * W + left];
        if (sy == last) { memcpy(out, out - W, dw * 4); continue; }   /* same line again */
        last = sy;
        const uint8_t *yp = f->y.data + sy * f->y.width;
        const uint8_t *cb = f->cb.data + (sy / 2) * f->cb.width;
        const uint8_t *cr = f->cr.data + (sy / 2) * f->cr.width;
        for (int x = 0; x < w - 1; x += 2) {   /* two dots share one colour */
            int u = cb[x / 2], v = cr[x / 2];
            const unsigned char *r = cl + 384 + rv[v], *g = cl + 384 - gu[u] - gv[v], *b = cl + 384 + bu[u];
            int l = ly[yp[x]];
            row[x] = b[l] << 16 | g[l] << 8 | r[l];
            l = ly[yp[x + 1]];
            row[x + 1] = b[l] << 16 | g[l] << 8 | r[l];
        }
        if (w & 1) row[w - 1] = row[w - 2];
        for (int x = 0; x < dw; x++) out[x] = row[xmap[x]];
    }
}

/* keeps the sound a quarter second ahead of the real clock */
static void feed_sound(plm_t *plm, double now, double *heard) {
    static short pcm[PLM_AUDIO_SAMPLES_PER_FRAME * 2];
    while (*heard < now + 0.25 && audsrv_available() >= (int)sizeof(pcm)) {
        plm_samples_t *a = plm_decode_audio(plm);
        if (!a) break;
        for (int i = 0; i < (int)a->count * 2; i++) {
            float v = a->interleaved[i] * 32767.0f;
            pcm[i] = v > 32767.0f ? 32767 : v < -32768.0f ? -32768 : (short)v;
        }
        audsrv_play_audio((const char *)pcm, a->count * 4);
        *heard += (double)a->count / afmt.freq;
    }
}

static double since(clock_t start) { return (double)(clock() - start) / CLOCKS_PER_SEC; }

/* ---- media panel ---- */
enum { M_NONE, M_STOP, M_PREV, M_NEXT, M_DELETE, M_PAUSE };
static unsigned pad_prev = 0xffff;

static void panel(const char *text) {
    rect(0, H - 16, W, 16, BLACK);
    draw(8, H - 14, text, WHITE, 1, 0, H);
}

/* what the controller asks for (only new presses count) */
static int media_key(void) {
    struct padButtonStatus b;
    int st = padGetState(0, 0);
    kbd_rawkey k;
    while (PS2KbdReadRaw(&k) > 0) {
        if (k.state != PS2KBD_RAWKEY_DOWN) continue;
        if (k.key == 0x29 || k.key == 0x42) return M_STOP;    /* Esc, F9 */
        if (k.key == 0x50) return M_PREV;                     /* Left */
        if (k.key == 0x4F) return M_NEXT;                     /* Right */
        if (k.key == 0x4C) return M_DELETE;                   /* Delete */
        if (k.key == 0x2C || k.key == 0x28) return M_PAUSE;   /* Space, Enter */
    }
    if ((st != PAD_STATE_STABLE && st != PAD_STATE_FINDCTP1) || !padRead(0, 0, &b)) return M_NONE;
    unsigned held = 0xffff ^ b.btns, down = held & ~pad_prev;
    pad_prev = held;
    if (down & PAD_CIRCLE) return M_STOP;
    if (down & (PAD_L1 | PAD_LEFT)) return M_PREV;
    if (down & (PAD_R1 | PAD_RIGHT)) return M_NEXT;
    if (down & PAD_TRIANGLE) return M_DELETE;
    if (down & PAD_CROSS) return M_PAUSE;
    return M_NONE;
}

/* MPEG-1 video with MP2 sound, read from the drive a piece at a time */
static int play_video(const char *path) {
    int act = M_NONE;
    pad_prev = 0xffff;
    stop_loading = 0;
    status("Opening video... (F9 stop)");
    plm_t *plm = plm_create_with_filename(path);
    if (!plm || plm_get_width(plm) <= 0) {
        if (plm) plm_destroy(plm);
        status("Not an MPEG-1 video");
        return M_NONE;
    }
    int sound = plm_get_num_audio_streams(plm) > 0;
    if (sound) {
        afmt.freq = plm_get_samplerate(plm);
        afmt.bits = 16;
        afmt.channels = 2;
        sound = afmt.freq > 0 && !audsrv_set_format(&afmt);
        audsrv_set_volume(MAX_VOLUME);
    }
    plm_set_audio_enabled(plm, sound);
    rect(0, 0, W, H, BLACK);
    flip();
    clock_t start = clock();
    double heard = 0, first = -1;
    int skipped = 0;
    plm_frame_t *f;
    while ((f = plm_decode_video(plm))) {
        act = media_key();
        if (act == M_PAUSE) {
            clock_t p = clock();
            panel("PAUSED  Space/X:play Esc/O:close Arrows:prev/next Del:delete");
            flip_rows(H - 16, H);
            while ((act = media_key()) == M_NONE) usleep(20000);
            start += clock() - p;   /* the pause does not count */
            if (act == M_PAUSE) act = M_NONE;
        }
        if (act != M_NONE) break;
        if (first < 0) first = f->time;
        double due = f->time - first;
        /* the sound follows the clock; a slow picture drops frames to catch up */
        if (sound) feed_sound(plm, since(start), &heard);
        if (since(start) > due + 0.08 && skipped < 11) { skipped++; continue; }
        while (since(start) < due) {
            if (sound) feed_sound(plm, since(start), &heard);
            usleep(2000);
        }
        skipped = 0;
        show_frame(f);
        flip_rows(vtop, vbottom);
        panel("Space/X:pause Esc/O:close Arrows:prev/next Del:delete");
        flip_rows(H - 16, H);
    }
    if (sound) audsrv_stop_audio();
    plm_destroy(plm);
    stop_loading = 0;
    status("Video finished");
    return act;
}

/* shows USB pictures and videos one after another, with delete */
static void media(const char *first) {
    static char list[200][URL], back[URL], dir[URL], file[URL];
    int n = 0, at = 0;
    snprintf(file, URL, "%s", first);
    char *slash = strrchr(file, '/');
    if (!slash) return;
    snprintf(dir, URL, "%.*s", (int)(slash - file + 1), file);
    DIR *d = opendir(dir);
    struct dirent *e;
    while (d && n < 200 && (e = readdir(d))) {
        if (!has_ext(e->d_name, " png jpg jpeg gif bmp webp mpg mpeg ")) continue;
        if (strlen(dir) + strlen(e->d_name) >= URL) continue;
        snprintf(list[n], URL, "%s%s", dir, e->d_name);
        if (!strcmp(list[n], file)) at = n;
        n++;
    }
    if (d) closedir(d);
    if (!n) return;
    snprintf(back, URL, "%s", cur);
    while (n) {
        int video = has_ext(list[at], " mpg mpeg "), act = M_NONE;
        if (video) act = play_video(list[at]);
        else {
            snprintf(cur, URL, "%s", list[at]);
            load();
        }
        if (act == M_NONE) {
            panel(video ? "Ended  Space/X:replay Esc/O:close Arrows:prev/next Del:delete"
                        : "Esc/O:close  Arrows/L1/R1:prev/next  Del/Triangle:delete");
            flip();
            pad_prev = 0xffff;
            while ((act = media_key()) == M_NONE || (act == M_PAUSE && !video)) usleep(20000);
        }
        if (act == M_STOP) break;
        if (act == M_PREV) at = (at + n - 1) % n;
        if (act == M_NEXT) at = (at + 1) % n;
        if (act == M_DELETE) {
            panel("Delete this file?  Del/Triangle: yes   Esc/O: no");
            flip();
            while ((act = media_key()) != M_DELETE && act != M_STOP) usleep(20000);
            if (act == M_DELETE && !unlink(list[at])) {
                n--;
                for (int i = at; i < n; i++) strcpy(list[i], list[i + 1]);
                if (at >= n) at = 0;
            }
        }
    }
    stop_loading = 0;
    snprintf(cur, URL, "%s", back);
    load();
}

static void visit(const char *to) {
    /* DuckDuckGo wraps every result in a redirect: go straight to the real address */
    const char *wrapped = strstr(to, "duckduckgo.com/l/?uddg=");
    if (wrapped) {
        static char real[URL];
        int n = 0;
        for (const char *p = wrapped + 23; *p && *p != '&' && n < URL - 1; p++) {
            unsigned v;
            if (*p == '%' && isxdigit((unsigned char)p[1]) && isxdigit((unsigned char)p[2])) {
                sscanf(p + 1, "%2x", &v);
                real[n++] = v;
                p += 2;
            } else real[n++] = *p;
        }
        real[n] = 0;
        to = real;
    }
    if (!strncmp(cur, "usb:", 4) && !strncmp(to, "mass:", 5) && has_ext(to, " png jpg jpeg gif bmp webp mpg mpeg ")) {
        media(to);
        return;
    }
    if (has_ext(to, " mpg mpeg ")) {
        if (!strncmp(to, "mass:", 5)) { play_video(to); return; }
    }
    if (is_audio(to) && !strncmp(to, "mass:", 5)) { play(to); return; }
    static char next[URL];
    snprintf(next, URL, "%s", to);
    if (cur[0]) {
        if (postbody[0]) snprintf(from, URL, "%s", cur);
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

static void encode(char *out, int max, const char *s) {
    int n = strlen(out);
    for (; *s && n < max - 4; s++) {
        if (isalnum((unsigned char)*s) || strchr("-._", *s)) out[n++] = *s;
        else if (*s == ' ') out[n++] = '+';
        else n += snprintf(out + n, 4, "%%%02X", (unsigned char)*s);
        out[n] = 0;
    }
}

/* a list of the USB drive over the page; the page and what was typed stay */
static int pick_file(char *out, int max) {
    static char names[200][128];
    static char folder[200];
    char dir[URL] = "mass:/";
    struct padButtonStatus b;
    unsigned last = 0xffff;
    for (;;) {
        int n = 0, at = 0, chosen = -1;
        if (strcmp(dir, "mass:/")) { strcpy(names[0], ".."); folder[0] = 1; n = 1; }
        DIR *d = opendir(dir);
        struct dirent *e;
        while (d && n < 200 && (e = readdir(d))) {
            struct stat st;
            char full[URL];
            if (e->d_name[0] == '.' || strlen(e->d_name) > 126) continue;
            snprintf(full, URL, "%s%s", dir, e->d_name);
            strcpy(names[n], e->d_name);
            folder[n++] = !stat(full, &st) && S_ISDIR(st.st_mode);
        }
        if (d) closedir(d);
        int draw_it = 1;
        while (chosen < 0) {
            if (draw_it) {
                rect(0, 0, W, H, WHITE);
                draw(24, 20, "Choose a file (Enter / Cross), cancel (Esc / Circle)", LINKC, 1, 0, H);
                draw(24, 36, d ? dir : "No USB drive found", BLACK, 1, 0, H);
                for (int i = at / 22 * 22; i < n && i < at / 22 * 22 + 22; i++) {
                    char line[80];
                    int y = 60 + (i % 22) * 16;
                    snprintf(line, sizeof(line), "%.68s%s", names[i], folder[i] ? "/" : "");
                    if (i == at) rect(20, y - 3, 600, 15, LINKC);
                    draw(24, y, line, i == at ? WHITE : BLACK, 1, 0, H);
                }
                flip();
                draw_it = 0;
            }
            int step = 0, ok = 0, quit = 0;
            kbd_rawkey k;
            while (PS2KbdReadRaw(&k) > 0) {
                if (k.state != PS2KBD_RAWKEY_DOWN) continue;
                if (k.key == 0x52) step--;
                if (k.key == 0x51) step++;
                if (k.key == 0x28 || k.key == 0x58 || k.key == 0x3A) ok = 1;
                if (k.key == 0x29) quit = 1;
            }
            int st = padGetState(0, 0);
            if ((st == PAD_STATE_STABLE || st == PAD_STATE_FINDCTP1) && padRead(0, 0, &b)) {
                unsigned held = 0xffff ^ b.btns, down = held & ~last;
                last = held;
                if (down & PAD_UP) step--;
                if (down & PAD_DOWN) step++;
                if (down & PAD_CROSS) ok = 1;
                if (down & PAD_CIRCLE) quit = 1;
            }
            if (quit) return 0;
            if (step && n) { at = (at + step % n + n) % n; draw_it = 1; }
            if (ok && n) chosen = at;
            usleep(16000);
        }
        if (!folder[chosen]) { snprintf(out, max, "%s%s", dir, names[chosen]); return 1; }
        if (!strcmp(names[chosen], "..")) {
            dir[strlen(dir) - 1] = 0;
            char *slash = strrchr(dir, '/');
            if (slash) slash[1] = 0;
        } else snprintf(dir + strlen(dir), URL - strlen(dir), "%s/", names[chosen]);
    }
}

#define UPLOAD_MAX (8 * 1024 * 1024)

/* the multipart body a form with files needs */
static int multipart(int form, int button) {
    char *m = malloc(UPLOAD_MAX + 65536);
    int n = 0, max = UPLOAD_MAX + 65536;
    if (!m) { status("Not enough memory"); return 0; }
    for (int f = 0; f < nfields; f++) {
        int type = fields[f].type;
        if (fields[f].form != form || !fields[f].name[0]) continue;
        if ((type == F_CHECK || type == F_RADIO) && !fields[f].on) continue;
        if (type == F_SUBMIT && f != button) continue;
        if (n > max - 2048) break;
        n += snprintf(m + n, max - n, "--ps2form7d81\r\nContent-Disposition: form-data; name=\"%s\"", fields[f].name);
        if (type != F_FILE) {
            n += snprintf(m + n, max - n, "\r\n\r\n%s\r\n", fields[f].value);
            continue;
        }
        const char *path = fields[f].value, *base = strrchr(path, '/');
        n += snprintf(m + n, max - n, "; filename=\"%s\"\r\nContent-Type: application/octet-stream\r\n\r\n",
                      base ? base + 1 : "");
        if (path[0]) {
            FILE *in = fopen(path, "rb");
            if (!in) { free(m); status("Cannot open that file"); return 0; }
            n += fread(m + n, 1, max - 1024 - n, in);
            int whole = fgetc(in) == EOF;
            fclose(in);
            if (!whole) { free(m); status("File too big to send (limit 8 MB)"); return 0; }
        }
        n += snprintf(m + n, max - n, "\r\n");
    }
    n += snprintf(m + n, max - n, "--ps2form7d81--\r\n");
    free(postraw);
    postraw = m;
    postrawlen = n;
    return 1;
}

/* sends the form; button is the one pressed, or -1 for Enter */
static void submit(int form, int button) {
    static char data[4096], to[URL];
    if (form < 0 || form >= nforms) { status("This button needs JavaScript"); return; }
    data[0] = 0;
    for (int f = 0; f < nfields; f++) {
        int type = fields[f].type;
        if (fields[f].form != form || !fields[f].name[0]) continue;
        if ((type == F_CHECK || type == F_RADIO) && !fields[f].on) continue;
        if (type == F_SUBMIT && f != button) continue;
        /* Google's results need full JavaScript, so use FrogFind for them */
        if (strstr(forms[form].action, "google.") && !strcmp(fields[f].name, "q")) {
            static char keep[URL];
            strcpy(keep, cur);
            search(fields[f].value);
            strcpy(to, cur);
            strcpy(cur, keep);
            visit(to);
            return;
        }
        if (data[0] && strlen(data) < sizeof(data) - 2) strcat(data, "&");
        encode(data, sizeof(data), fields[f].name);
        if (strlen(data) < sizeof(data) - 2) strcat(data, "=");
        encode(data, sizeof(data), fields[f].value);
    }
    snprintf(to, URL, "%s", forms[form].action);
    if (forms[form].post && forms[form].multi) {
        if (!multipart(form, button)) return;
        snprintf(from, URL, "%s", cur);
    } else if (forms[form].post) strcpy(postbody, data);
    else {
        to[strcspn(to, "?")] = 0;
        snprintf(to + strlen(to), URL - strlen(to), "?%s", data);
    }
    visit(to);
}

/* Enter in a box: keep the text; a lone search box also sends itself */
static void keep_text(int send) {
    int f = editf, others = 0;
    editing = 0;
    editf = -1;
    if (f < 0 || f >= nfields) return;
    snprintf(fields[f].value, sizeof(fields[f].value), "%s", addr);
    for (int i = 0; i < nfields; i++)
        if (i != f && fields[i].form == fields[f].form && fields[i].type <= F_AREA) others = 1;
    if (send && !others && fields[f].type == F_TEXT && fields[f].form >= 0) submit(fields[f].form, -1);
}

static void go(void) {
    static char to[URL];
    if (editf >= 0) { keep_text(1); return; }
    editing = 0;
    if (!addr[0]) return;
    if (strstr(addr, "://") || !strncmp(addr, "mass:", 5)) snprintf(to, URL, "%s", addr);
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
    static char html[1100];
    snprintf(html, sizeof(html), "<h1>Settings</h1><p>Click a line to change it.</p>"
             "<p><a href=set:js>JavaScript: %s</a></p><p><a href=set:img>Pictures: %s</a></p>"
             "<p><a href=set:cookie>Cookies: %s</a></p><p><a href=set:css>Styles (CSS): %s</a></p><p><a href=set:usb>Open USB files</a></p><p><a href=set:dl>Downloads</a></p><p><a href=set:close>Back to the page</a></p>",
             opt_js ? "ON" : "OFF", opt_img ? "ON" : "OFF", opt_cookie ? "ON" : "OFF", opt_css ? "ON" : "OFF");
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
    else if (!strcmp(s, "set:css")) opt_css = !opt_css;
    else if (!strcmp(s, "set:usb")) { visit("usb:mass:/"); return; }
    else if (!strcmp(s, "set:dl")) { visit("dl:"); return; }
    else if (!strcmp(s, "set:folder")) { visit("usb:mass:/Downloads/"); return; }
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
    if (link && !strncmp(links[link - 1], "usb:", 4)) {
        int i = atoi(links[link - 1] + 4);
        char to[URL];
        if (i < 0 || i >= nfiles) return;
        editing = 0;
        if (isdir[i]) { snprintf(to, URL, "usb:%s/", files[i]); visit(to); }
        else { snprintf(to, URL, "%s", files[i]); visit(to); }
        return;
    }
    if (link && !strncmp(links[link - 1], "dlo:", 4)) {
        int i = atoi(links[link - 1] + 4);
        char to[URL];
        if (i < 0 || i >= ndls || !dls[i].ok) return;
        snprintf(to, URL, "%s", dls[i].path);
        editing = 0;
        if (is_audio(to) || has_ext(to, " png jpg jpeg gif bmp webp htm html txt mpg mpeg ")) visit(to);
        else status("This type of file cannot be opened");
        return;
    }
    if (link && !strncmp(links[link - 1], "set:", 4)) { setting(links[link - 1]); return; }
    if (editf >= 0 && editing) keep_text(0);   /* clicking elsewhere keeps what was typed */
    if (link && !strncmp(links[link - 1], "fld:", 4)) {
        int f = atoi(links[link - 1] + 4), type = fields[f].type;
        if (type == F_SUBMIT) submit(fields[f].form, f);
        else if (type == F_CHECK) fields[f].on = !fields[f].on;
        else if (type == F_SELECT) {
            if (fields[f].nopt) {
                fields[f].sel = (fields[f].sel + 1) % fields[f].nopt;
                const char *v = option(f, fields[f].sel);
                snprintf(fields[f].value, sizeof(fields[f].value), "%s", v + strlen(v) + 1);
            } else status("This list is filled by JavaScript");
        } else if (type == F_FILE) {
            char path[URL];
            if (pick_file(path, URL)) snprintf(fields[f].value, sizeof(fields[f].value), "%s", path);
        }
        else if (type == F_RADIO) {
            for (int i = 0; i < nfields; i++)
                if (fields[i].type == F_RADIO && fields[i].form == fields[f].form && !strcmp(fields[i].name, fields[f].name))
                    fields[i].on = i == f;
        } else {
            editf = f;
            editing = 1;
            snprintf(addr, URL, "%s", fields[f].value);
        }
        return;
    }
    int gobtn = py >= 14 && py < 40 && px >= 566 && px < 616;
    if (py < TOP && !(gobtn && editing)) editf = -1;
    if (py >= 16 && py < 38 && px >= 24 && px < 72) { editing = 0; back(); }
    else if (py >= 16 && py < 38 && px >= 80 && px < 562) { editing = 1; addr[0] = 0; }
    else if (gobtn) { if (editing) go(); else { editing = 1; addr[0] = 0; } }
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

/* save a link, or this page, then show the Downloads page */
static void download(const char *url) {
    static char old[URL];
    if (!url[0] || strncmp(url, "http", 4)) { status("Nothing to download here"); return; }
    stop_loading = 0;
    strcpy(old, cur);
    snprintf(cur, URL, "%s", url);
    char *body = fetch();
    if (body) save_reply(body);
    strcpy(cur, old);
    if (body) visit("dl:");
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
    int analog = 0, over = 0, arrows = 0, shift = 0, speed = 3, pages = 0, glide = 4;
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
        if (down & PAD_L1) move = -(BOT - TOP - 24);
        if (down & PAD_R1) move = BOT - TOP - 24;
        if (down & PAD_TRIANGLE) { editf = -1; editing = 1; addr[0] = 0; dirty = 1; }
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
            if (k.key == 0x4B || k.key == 0x4E) {   /* Page Up / Down: glide while held */
                int pg = k.key == 0x4B ? 1 : 2;
                pages = on ? pages | pg : pages & ~pg;
                continue;
            }
            if (!on || bit) continue;
            dirty = 1;
            if (k.key == 0x3B) { download(target()); dirty = 0; } /* F2 */
            else if (k.key == 0x3F) { editing = 0; visit("dl:"); }   /* F6: Downloads */
            else if (k.key == 0x44) { editing = 0; visit("usb:mass:/"); }   /* F11: USB files */
            else if (k.key == 0x45) toggle_480p();                  /* F12 */
            else if (k.key == 0x3C) settings_page();                /* F3 */
            else if (k.key == 0x3A) click();                                      /* F1 */
            else if (k.key == 0x3D) { editf = -1; editing = 1; addr[0] = 0; } /* F4 */
            else if (k.key == 0x3E) { editing = 0; back(); }                 /* F5 */
            else if (k.key == 0x42) { stop_loading = 1; status("Stopped"); } /* F9: Stop */
            else if (k.key == 0x43) { if (cur[0]) { editing = 0; load(); } } /* F10: Reload */
            else {
                char c = typed(k.key, shift);
                if (!c) continue;
                if (!editing) { editf = -1; editing = 1; addr[0] = 0; if (c == '\n') continue; }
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
        /* smooth scrolling: starts slow, speeds up while held */
        int up = (held & PAD_UP) || (pages & 1), dn = (held & PAD_DOWN) || (pages & 2);
        /* arrow keys pushing against the top or bottom of the page scroll it too */
        if ((arrows & 8) && py < TOP && scroll > 0) { py = TOP; up = 1; }
        if ((arrows & 4) && py > BOT - 12 && scroll < docy + lineh - (BOT - TOP)) { py = BOT - 12; dn = 1; }
        if (up || dn) {
            move += up ? -glide : glide;
            if (glide < 16) glide++;
        } else glide = 4;
        if (px < 0) px = 0;
        if (py < 0) py = 0;
        if (px > W - 12) px = W - 12;
        if (py > H - 12) py = H - 12;
        if (move) { scroll_by(move); dirty = 1; }
        if (tick()) dirty = 1;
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
    fileXioInit();   /* lets fopen() and opendir() see the USB drive */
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
    static char home[] = "<h1>PS2 Browser - version 25 (HTML 4.01 + CSS)</h1><p>Type words to search, or an address, then press Enter.</p>"
        "<ul><li>Arrows: move pointer<li>F1: click<li>F2: download<li>F3 or START: settings<li>F4: new address<li>F5: back<li>F6: downloads<li>F9: stop loading<li>F10: reload<li>F11: USB files<li>Hold Page Up/Down: scroll</ul>"
        "<script>document.write('<p>JavaScript engine: Duktape active!</p>');</script>";
    render(home);
    present();
    browse();
}
