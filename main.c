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
#include <wolfssl/options.h>
#include <wolfssl/ssl.h>

#define IRX(n) extern unsigned char n[]; extern unsigned int size_##n;
IRX(dev9_irx) IRX(netman_irx) IRX(smap_irx) IRX(usbd_irx) IRX(kbd_irx)
#define LOAD(n) SifExecModuleBuffer(n, size_##n, 0, NULL, NULL)

#define PAGE_MAX (192*1024)
#define LINKS 200
#define URL 512
static char page[PAGE_MAX + 1], links[LINKS][URL], cur[URL], hist[16][URL];
static int nlinks, col, row, nhist, quit;

/* case-insensitive strstr */
static char *findi(char *s, const char *find) {
    size_t n = strlen(find);
    for (; *s; s++)
        if (!strncasecmp(s, find, n)) return s;
    return NULL;
}

static char key(void) {
    char c;
    while (!PS2KbdRead(&c)) usleep(10000);
    return c;
}

static void readline(char *s, int max) {
    int n = 0;
    for (;;) {
        char c = key();
        if (c == '\n' || c == '\r') break;
        if (c == 7 || c == 8 || c == 127) {
            if (n) { n--; scr_printf("\r> %.*s  ", n > 70 ? 70 : n, s + (n > 70 ? n - 70 : 0));
                     scr_printf("\r> %.*s", n > 70 ? 70 : n, s + (n > 70 ? n - 70 : 0)); }
        } else if (c >= 32 && c < 127 && n < max - 1) {
            s[n++] = c;
            scr_printf("%c", c);
        }
    }
    s[n] = 0;
    scr_printf("\n");
}

static void newline(void) {
    scr_printf("\n");
    col = 0;
    if (++row >= 22 && !quit) {
        scr_printf("-- Enter: more   q: stop --");
        if (key() == 'q') quit = 1;
        scr_clear();
        row = 0;
    }
}

static void word(const char *w) {
    int n = strlen(w);
    if (quit || !n) return;
    if (col && col + n + 1 > 76) newline();
    if (quit) return;
    scr_printf("%s%s", col ? " " : "", w);
    col += n + (col ? 1 : 0);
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

static void resolve(const char *h, char *out) {
    char host[URL], *p;
    if (!strncmp(h, "http://", 7) || !strncmp(h, "https://", 8)) { snprintf(out, URL, "%s", h); return; }
    if (!strncmp(h, "//", 2)) { snprintf(out, URL, "%.*s%s", (int)strcspn(cur, "/"), cur, h); return; }
    snprintf(host, URL, "%s", cur);
    int skip = !strncmp(host, "https://", 8) ? 8 : 7;
    p = strchr(host + skip, '/');
    if (h[0] == '/') { if (p) *p = 0; snprintf(out, URL, "%.200s%.300s", host, h); return; }
    p = strrchr(host + skip, '/');
    if (p) *p = 0;
    snprintf(out, URL, "%.200s/%.300s", host, h);
}

static void render(char *s) {
    char w[72], tag[700];
    int n = 0, skip = 0;
    nlinks = col = row = quit = 0;
    scr_clear();
    while (*s && !quit) {
        if (*s == '<') {
            if (!strncmp(s, "<!--", 4)) { char *e = strstr(s, "-->"); if (!e) break; s = e + 3; continue; }
            int t = 0;
            for (s++; *s && *s != '>'; s++) if (t < (int)sizeof(tag) - 1) tag[t++] = *s;
            tag[t] = 0;
            if (*s) s++;
            w[n] = 0; word(w); n = 0;
            if (!strncasecmp(tag, "script", 6) || !strncasecmp(tag, "style", 5)) skip = 1;
            else if (!strncasecmp(tag, "/script", 7) || !strncasecmp(tag, "/style", 6)) skip = 0;
            else if (!skip && tolower((unsigned char)tag[0]) == 'a' && isspace((unsigned char)tag[1])) {
                char *h = findi(tag, "href=");
                if (h && nlinks < LINKS) {
                    char q = h[5], href[URL];
                    int quoted = (q == '"' || q == '\''), i = 0;
                    for (h += 5 + quoted; *h && i < URL - 1 && (quoted ? *h != q : !isspace((unsigned char)*h)); h++) {
                        href[i++] = *h;
                        if (!strncmp(h, "&amp;", 5)) h += 4;
                    }
                    href[i] = 0;
                    resolve(href, links[nlinks++]);
                    char num[8];
                    snprintf(num, 8, "[%d]", nlinks);
                    word(num);
                }
            } else if (strchr("pPbBdDhHlLtTuUoO/", tag[0])) {
                const char *m = tag + (tag[0] == '/');
                if (!strncasecmp(m, "p", 1) || !strncasecmp(m, "br", 2) || !strncasecmp(m, "div", 3) ||
                    !strncasecmp(m, "li", 2) || !strncasecmp(m, "tr", 2) || tolower((unsigned char)m[0]) == 'h')
                    if (col) newline();
            }
            continue;
        }
        char c = *s++;
        if (skip) continue;
        if (c == '&') {
            if (!strncmp(s, "amp;", 4)) s += 4;
            else if (!strncmp(s, "lt;", 3)) { c = '<'; s += 3; }
            else if (!strncmp(s, "gt;", 3)) { c = '>'; s += 3; }
            else if (!strncmp(s, "quot;", 5)) { c = '"'; s += 5; }
            else if (!strncmp(s, "nbsp;", 5)) { c = ' '; s += 5; }
        }
        if (isspace((unsigned char)c)) { w[n] = 0; word(w); n = 0; }
        else if ((unsigned char)c >= 32 && (unsigned char)c < 127) {
            w[n++] = c;
            if (n == 70) { w[n] = 0; word(w); n = 0; }
        }
    }
    w[n] = 0; word(w);
    scr_printf("\n");
}

/* returns body, or NULL after printing why */
static char *fetch(void) {
    for (int hop = 0; hop < 5; hop++) {
        char host[256], req[1024];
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
        scr_printf("Loading %.60s ...\n", cur);
        struct hostent *he = gethostbyname(host);
        if (!he) { scr_printf("Cannot find that site\n"); return NULL; }
        struct sockaddr_in a;
        memset(&a, 0, sizeof(a));
        a.sin_family = AF_INET;
        a.sin_port = htons(port);
        memcpy(&a.sin_addr, he->h_addr_list[0], 4);
        s = socket(AF_INET, SOCK_STREAM, 0);
        if (s < 0 || connect(s, (struct sockaddr *)&a, sizeof(a)) < 0) {
            scr_printf("Connection failed\n");
            if (s >= 0) disconnect(s);
            return NULL;
        }
        n = snprintf(req, sizeof(req), "GET %s HTTP/1.0\r\nHost: %s\r\nUser-Agent: PS2Browser/1\r\n"
                     "Accept-Encoding: identity\r\nConnection: close\r\n\r\n", path, host);
        if (tls) {
            ssl = wolfSSL_new(ctx);
            if (!ssl) { scr_printf("HTTPS setup failed\n"); disconnect(s); return NULL; }
#ifdef HAVE_SNI
            wolfSSL_UseSNI(ssl, WOLFSSL_SNI_HOST_NAME, host, strlen(host));
#endif
            wolfSSL_SetIOReadCtx(ssl, &s);
            wolfSSL_SetIOWriteCtx(ssl, &s);
            if (wolfSSL_connect(ssl) != WOLFSSL_SUCCESS) {
                scr_printf("Secure connection error %d\n", wolfSSL_get_error(ssl, 0));
                wolfSSL_free(ssl);
                disconnect(s);
                return NULL;
            }
            wolfSSL_write(ssl, req, n);
            while (len < PAGE_MAX && (n = wolfSSL_read(ssl, page + len, PAGE_MAX - len)) > 0) len += n;
            wolfSSL_free(ssl);
        } else {
            send(s, req, n, 0);
            while (len < PAGE_MAX && (n = recv(s, page + len, PAGE_MAX - len, 0)) > 0) len += n;
        }
        disconnect(s);
        page[len] = 0;
        char *body = strstr(page, "\r\n\r\n");
        if (!body) { scr_printf("Bad reply from server\n"); return NULL; }
        *body = 0;
        body += 4;
        char *loc = findi(page, "\r\nLocation:");
        if (!loc || !strchr("3", page[9])) return body;
        char to[URL], next[URL];
        for (loc += 11; *loc == ' '; loc++);
        snprintf(to, URL, "%.*s", (int)strcspn(loc, "\r\n"), loc);
        resolve(to, next);
        strcpy(cur, next);
    }
    scr_printf("Too many redirects\n");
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

int main(void) {
    char in[URL];
    SifInitRpc(0);
    while (!SifIopReset("", 0));
    while (!SifIopSync());
    SifInitRpc(0);
    SifLoadFileInit();
    sbv_patch_enable_lmb();
    init_scr();
    LOAD(dev9_irx); LOAD(netman_irx); LOAD(smap_irx); LOAD(usbd_irx); LOAD(kbd_irx);
    PS2KbdInit();
    PS2KbdSetReadmode(PS2KBD_READMODE_NORMAL);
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
    for (;;) {
        scr_printf("\nSearch, type a URL or link number, or b (back)\n> ");
        readline(in, URL - 8);
        if (!in[0]) continue;
        int num = atoi(in), back = !strcmp(in, "b");
        char old[URL];
        strcpy(old, cur);
        if (back) {
            if (!nhist) continue;
            strcpy(cur, hist[--nhist]);
        } else if (num > 0 && num <= nlinks && strspn(in, "0123456789") == strlen(in)) {
            strcpy(cur, links[num - 1]);
        } else if (strstr(in, "://")) strcpy(cur, in);
        else if (strchr(in, ' ') || !strchr(in, '.')) search(in);
        else snprintf(cur, URL, "http://%s", in);
        if (!back && old[0]) {
            if (nhist == 16) { memmove(hist[0], hist[1], 15 * URL); nhist--; }
            strcpy(hist[nhist++], old);
        }
        char *body = fetch();
        if (body) render(body);
    }
}
