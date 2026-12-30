/*
 * tant_aead_cli.c — Standalone RFC 8439 ChaCha20-Poly1305 9-Suite Verifier,
 * Audit-Hardening Checker (CPUID, Win64 RtlVirtualUnwind, ZMM Scrubbing, Counter/NULL/Overlap),
 * Throughput Benchmark (with volatile barriers & Radix-2^64 C baseline), and Seal/Open CLI.
 *
 * Dynamically loads Tant's Lean-emitted native library (which itself has 0 external imports/NEEDED):
 *   - Windows x64: LoadLibraryA("tant_chacha20_poly1305.dll") (this CLI binary imports KERNEL32.dll only)
 *   - Linux x64  : dlopen("./tant_chacha20_poly1305.so", RTLD_NOW)
 */
#define TANT_NO_PROTOTYPES
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "tant_chacha20_poly1305.h"

#ifdef _WIN32
  #define WIN32_LEAN_AND_MEAN
  #include <windows.h>
  #ifdef _MSC_VER
    #include <intrin.h>
  #endif
  static double now_sec(void) {
    static LARGE_INTEGER freq = {0};
    if (!freq.QuadPart) QueryPerformanceFrequency(&freq);
    LARGE_INTEGER t; QueryPerformanceCounter(&t);
    return (double)t.QuadPart / (double)freq.QuadPart;
  }
  typedef HMODULE LibHandle;
  static LibHandle lib_open(const char* p) { return LoadLibraryA(p); }
  static int lib_load_sym(LibHandle h, const char* s, void* fnOut, size_t fnSz) {
    FARPROC p = GetProcAddress(h, s);
    if (!p) return -1;
    memcpy(fnOut, &p, fnSz);
    return 0;
  }
  static void lib_close(LibHandle h) { if (h) FreeLibrary(h); }
  #define DEFAULT_LIB_PATH "tant_chacha20_poly1305.dll"
#else
  #include <dlfcn.h>
  #include <time.h>
  static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
  }
  typedef void* LibHandle;
  static LibHandle lib_open(const char* p) { return dlopen(p, RTLD_NOW); }
  static int lib_load_sym(LibHandle h, const char* s, void* fnOut, size_t fnSz) {
    void* p = dlsym(h, s);
    if (!p) return -1;
    memcpy(fnOut, &p, fnSz);
    return 0;
  }
  static void lib_close(LibHandle h) { if (h) dlclose(h); }
  #define DEFAULT_LIB_PATH "./tant_chacha20_poly1305.so"
#endif

/* ============================================================================
 * Independent Clean-Room C99 RFC 8439 Reference Oracles
 *   - Radix-2^26 Poly1305: independent limb representation for differential verification
 *   - Radix-2^64 Poly1305: apples-to-apples C baseline for throughput benchmark (L1)
 * ============================================================================ */
static uint32_t load_le32(const uint8_t* p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static uint64_t load_le64(const uint8_t* p) {
  return (uint64_t)load_le32(p) | ((uint64_t)load_le32(p + 4) << 32);
}
static void store_le32(uint8_t* p, uint32_t v) {
  p[0] = (uint8_t)(v & 0xFFu);         p[1] = (uint8_t)((v >> 8) & 0xFFu);
  p[2] = (uint8_t)((v >> 16) & 0xFFu); p[3] = (uint8_t)((v >> 24) & 0xFFu);
}
static void store_le64(uint8_t* p, uint64_t v) {
  store_le32(p, (uint32_t)(v & 0xFFFFFFFFu));
  store_le32(p + 4, (uint32_t)(v >> 32));
}
static uint32_t rotl32(uint32_t x, unsigned int n) { return (x << n) | (x >> (32u - n)); }

#define QR(a,b,c,d) do { \
  a += b; d ^= a; d = rotl32(d, 16u); \
  c += d; b ^= c; b = rotl32(b, 12u); \
  a += b; d ^= a; d = rotl32(d,  8u); \
  c += d; b ^= c; b = rotl32(b,  7u); \
} while (0)

static void ref_chacha20_block(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12], uint8_t out[64]) {
  uint32_t s[16], x[16];
  s[0] = 0x61707865u; s[1] = 0x3320646eu; s[2] = 0x79622d32u; s[3] = 0x6b206574u;
  for (size_t i = 0; i < 8; i++) s[4 + i] = load_le32(key + i * 4);
  s[12] = counter;
  for (size_t i = 0; i < 3; i++) s[13 + i] = load_le32(nonce + i * 4);
  memcpy(x, s, sizeof(s));
  for (int r = 0; r < 10; r++) {
    QR(x[0], x[4], x[ 8], x[12]); QR(x[1], x[5], x[ 9], x[13]);
    QR(x[2], x[6], x[10], x[14]); QR(x[3], x[7], x[11], x[15]);
    QR(x[0], x[5], x[10], x[15]); QR(x[1], x[6], x[11], x[12]);
    QR(x[2], x[7], x[ 8], x[13]); QR(x[3], x[4], x[ 9], x[14]);
  }
  for (size_t i = 0; i < 16; i++) store_le32(out + i * 4, x[i] + s[i]);
}

static void ref_chacha20_xor(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12],
                             const uint8_t* src, uint8_t* dst, size_t len) {
  uint8_t blk[64];
  size_t off = 0;
  while (off < len) {
    ref_chacha20_block(key, counter++, nonce, blk);
    size_t n = (len - off > 64) ? 64 : (len - off);
    for (size_t i = 0; i < n; i++) dst[off + i] = src[off + i] ^ blk[i];
    off += n;
  }
}

/* Oracle A: Clean-room Radix-2^26 Poly1305 (independent limb representation) */
typedef struct { uint32_t r[5], h[5], pad[4]; } RefPoly26;

static void ref_poly26_init(RefPoly26* st, const uint8_t key[32]) {
  st->r[0] = (load_le32(key +  0)      ) & 0x3ffffffu;
  st->r[1] = (load_le32(key +  3) >>  2) & 0x3ffff03u;
  st->r[2] = (load_le32(key +  6) >>  4) & 0x3ffc0ffu;
  st->r[3] = (load_le32(key +  9) >>  6) & 0x3f03fffu;
  st->r[4] = (load_le32(key + 12) >>  8) & 0x00fffffu;
  memset(st->h, 0, sizeof(st->h));
  for (size_t i = 0; i < 4; i++) st->pad[i] = load_le32(key + 16 + i * 4);
}

static void ref_poly26_block(RefPoly26* st, const uint8_t m[16], uint32_t hibit) {
  uint32_t r0 = st->r[0], r1 = st->r[1], r2 = st->r[2], r3 = st->r[3], r4 = st->r[4];
  uint32_t s1 = r1 * 5u, s2 = r2 * 5u, s3 = r3 * 5u, s4 = r4 * 5u;
  uint32_t h0 = st->h[0], h1 = st->h[1], h2 = st->h[2], h3 = st->h[3], h4 = st->h[4];
  h0 += (load_le32(m +  0)      ) & 0x3ffffffu;
  h1 += (load_le32(m +  3) >>  2) & 0x3ffffffu;
  h2 += (load_le32(m +  6) >>  4) & 0x3ffffffu;
  h3 += (load_le32(m +  9) >>  6) & 0x3ffffffu;
  h4 += (load_le32(m + 12) >>  8) | hibit;
  uint64_t d0 = (uint64_t)h0*r0 + (uint64_t)h1*s4 + (uint64_t)h2*s3 + (uint64_t)h3*s2 + (uint64_t)h4*s1;
  uint64_t d1 = (uint64_t)h0*r1 + (uint64_t)h1*r0 + (uint64_t)h2*s4 + (uint64_t)h3*s3 + (uint64_t)h4*s2;
  uint64_t d2 = (uint64_t)h0*r2 + (uint64_t)h1*r1 + (uint64_t)h2*r0 + (uint64_t)h3*s4 + (uint64_t)h4*s3;
  uint64_t d3 = (uint64_t)h0*r3 + (uint64_t)h1*r2 + (uint64_t)h2*r1 + (uint64_t)h3*r0 + (uint64_t)h4*s4;
  uint64_t d4 = (uint64_t)h0*r4 + (uint64_t)h1*r3 + (uint64_t)h2*r2 + (uint64_t)h3*r1 + (uint64_t)h4*r0;
  uint32_t c;
  c = (uint32_t)(d0 >> 26); h0 = (uint32_t)d0 & 0x3ffffffu; d1 += c;
  c = (uint32_t)(d1 >> 26); h1 = (uint32_t)d1 & 0x3ffffffu; d2 += c;
  c = (uint32_t)(d2 >> 26); h2 = (uint32_t)d2 & 0x3ffffffu; d3 += c;
  c = (uint32_t)(d3 >> 26); h3 = (uint32_t)d3 & 0x3ffffffu; d4 += c;
  c = (uint32_t)(d4 >> 26); h4 = (uint32_t)d4 & 0x3ffffffu; h0 += c * 5u;
  c = h0 >> 26; h0 &= 0x3ffffffu; h1 += c;
  st->h[0] = h0; st->h[1] = h1; st->h[2] = h2; st->h[3] = h3; st->h[4] = h4;
}

static void ref_poly26_update(RefPoly26* st, const uint8_t* msg, size_t len, int isAeadPad) {
  size_t off = 0;
  while (off + 16 <= len) { ref_poly26_block(st, msg + off, 1u << 24); off += 16; }
  if (off < len) {
    uint8_t blk[16] = {0};
    memcpy(blk, msg + off, len - off);
    if (!isAeadPad) { blk[len - off] = 1; ref_poly26_block(st, blk, 0u); }
    else            { ref_poly26_block(st, blk, 1u << 24); }
  }
}

static void ref_poly26_finish(RefPoly26* st, uint8_t tag[16]) {
  uint32_t h0 = st->h[0], h1 = st->h[1], h2 = st->h[2], h3 = st->h[3], h4 = st->h[4];
  uint32_t c;
  c = h1 >> 26; h1 &= 0x3ffffffu; h2 += c;
  c = h2 >> 26; h2 &= 0x3ffffffu; h3 += c;
  c = h3 >> 26; h3 &= 0x3ffffffu; h4 += c;
  c = h4 >> 26; h4 &= 0x3ffffffu; h0 += c * 5u;
  c = h0 >> 26; h0 &= 0x3ffffffu; h1 += c;
  uint32_t g0 = h0 + 5u; c = g0 >> 26; g0 &= 0x3ffffffu;
  uint32_t g1 = h1 + c;  c = g1 >> 26; g1 &= 0x3ffffffu;
  uint32_t g2 = h2 + c;  c = g2 >> 26; g2 &= 0x3ffffffu;
  uint32_t g3 = h3 + c;  c = g3 >> 26; g3 &= 0x3ffffffu;
  uint32_t g4 = h4 + c - (1u << 26);
  uint32_t mask = (g4 >> 31) - 1u;
  g0 &= mask; g1 &= mask; g2 &= mask; g3 &= mask; g4 &= mask;
  mask = ~mask;
  h0 = (h0 & mask) | g0; h1 = (h1 & mask) | g1; h2 = (h2 & mask) | g2;
  h3 = (h3 & mask) | g3; h4 = (h4 & mask) | g4;
  h0 = ((h0      ) | (h1 << 26)) & 0xffffffffu;
  h1 = ((h1 >>  6) | (h2 << 20)) & 0xffffffffu;
  h2 = ((h2 >> 12) | (h3 << 14)) & 0xffffffffu;
  h3 = ((h3 >> 18) | (h4 <<  8)) & 0xffffffffu;
  uint64_t f;
  f = (uint64_t)h0 + st->pad[0]; h0 = (uint32_t)f;
  f = (uint64_t)h1 + st->pad[1] + (f >> 32); h1 = (uint32_t)f;
  f = (uint64_t)h2 + st->pad[2] + (f >> 32); h2 = (uint32_t)f;
  f = (uint64_t)h3 + st->pad[3] + (f >> 32); h3 = (uint32_t)f;
  store_le32(tag +  0, h0); store_le32(tag +  4, h1);
  store_le32(tag +  8, h2); store_le32(tag + 12, h3);
}

static void ref_aead_seal_26(const uint8_t key[32], const uint8_t nonce[12],
                             const uint8_t* aad, size_t aadLen,
                             const uint8_t* pt, size_t ptLen,
                             uint8_t* ct, uint8_t tag[16]) {
  uint8_t otk[64];
  ref_chacha20_block(key, 0u, nonce, otk);
  ref_chacha20_xor(key, 1u, nonce, pt, ct, ptLen);
  RefPoly26 st; ref_poly26_init(&st, otk);
  ref_poly26_update(&st, aad, aadLen, 1);
  ref_poly26_update(&st, ct, ptLen, 1);
  uint8_t lens[16];
  store_le64(lens, (uint64_t)aadLen);
  store_le64(lens + 8, (uint64_t)ptLen);
  ref_poly26_update(&st, lens, 16, 1);
  ref_poly26_finish(&st, tag);
}

/* Oracle B: Apples-to-apples Radix-2^64 C Poly1305 for benchmark parity (L1) */
typedef struct { uint64_t r0, r1, s1, h0, h1, h2, pad0, pad1; } RefPoly64;

#if defined(__SIZEOF_INT128__)
__extension__ typedef unsigned __int128 tant_u128;
#endif

static void mul64x64(uint64_t a, uint64_t b, uint64_t* lo, uint64_t* hi) {
#if defined(_MSC_VER) && defined(_M_X64)
  *lo = _umul128(a, b, hi);
#elif defined(__SIZEOF_INT128__)
  tant_u128 p = (tant_u128)a * (tant_u128)b;
  *lo = (uint64_t)p;
  *hi = (uint64_t)(p >> 64);
#else
  uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32;
  uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32;
  uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
  uint64_t mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
  *lo = (p00 & 0xFFFFFFFFULL) | (mid << 32);
  *hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
#endif
}

static void ref_poly64_init(RefPoly64* st, const uint8_t key[32]) {
  st->r0 = load_le64(key + 0) & 0x0ffffffc0fffffffULL;
  st->r1 = load_le64(key + 8) & 0x0ffffffc0ffffffcULL;
  st->s1 = st->r1 + (st->r1 >> 2);
  st->h0 = 0; st->h1 = 0; st->h2 = 0;
  st->pad0 = load_le64(key + 16);
  st->pad1 = load_le64(key + 24);
}

static void ref_poly64_block(RefPoly64* st, uint64_t m0, uint64_t m1, uint64_t hibit) {
  uint64_t h0 = st->h0 + m0;
  uint64_t c0 = (h0 < st->h0) ? 1ULL : 0ULL;
  uint64_t h1a = st->h1 + m1;
  uint64_t c1a = (h1a < st->h1) ? 1ULL : 0ULL;
  uint64_t h1 = h1a + c0;
  uint64_t c1b = (h1 < h1a) ? 1ULL : 0ULL;
  uint64_t h2 = st->h2 + hibit + c1a + c1b;

  uint64_t p0l, p0h, p1l, p1h, p2l, p2h, p3l, p3h;
  mul64x64(h0, st->r0, &p0l, &p0h);
  mul64x64(h1, st->s1, &p1l, &p1h);
  uint64_t d0 = p0l + p1l;
  uint64_t t0h = p0h + p1h + ((d0 < p0l) ? 1ULL : 0ULL);

  mul64x64(h0, st->r1, &p2l, &p2h);
  mul64x64(h1, st->r0, &p3l, &p3h);
  uint64_t t1a = p2l + p3l;
  uint64_t t1h = p2h + p3h + ((t1a < p2l) ? 1ULL : 0ULL);
  uint64_t h2s1 = h2 * st->s1;
  uint64_t t1b = t1a + h2s1;
  t1h += (t1b < t1a) ? 1ULL : 0ULL;
  uint64_t d1 = t1b + t0h;
  t1h += (d1 < t1b) ? 1ULL : 0ULL;
  uint64_t d2 = t1h + h2 * st->r0;

  uint64_t c = d2 >> 2;
  uint64_t nh2 = d2 & 3ULL;
  uint64_t add = c + (c << 2);
  uint64_t nh0 = d0 + add;
  uint64_t k0 = (nh0 < d0) ? 1ULL : 0ULL;
  uint64_t nh1 = d1 + k0;
  uint64_t k1 = (nh1 < d1) ? 1ULL : 0ULL;
  st->h0 = nh0; st->h1 = nh1; st->h2 = nh2 + k1;
}

static void ref_poly64_update(RefPoly64* st, const uint8_t* msg, size_t len, int isAeadPad) {
  size_t off = 0;
  while (off + 16 <= len) {
    ref_poly64_block(st, load_le64(msg + off), load_le64(msg + off + 8), 1ULL);
    off += 16;
  }
  if (off < len) {
    uint8_t blk[16] = {0};
    memcpy(blk, msg + off, len - off);
    if (!isAeadPad) { blk[len - off] = 1; ref_poly64_block(st, load_le64(blk), load_le64(blk + 8), 0ULL); }
    else            { ref_poly64_block(st, load_le64(blk), load_le64(blk + 8), 1ULL); }
  }
}

static void ref_poly64_finish(const RefPoly64* st, uint8_t tag[16]) {
  uint64_t g0 = st->h0 + 5ULL;
  uint64_t c0 = (g0 < st->h0) ? 1ULL : 0ULL;
  uint64_t g1 = st->h1 + c0;
  uint64_t c1 = (g1 < st->h1) ? 1ULL : 0ULL;
  uint64_t g2 = st->h2 + c1;
  uint64_t mask = (uint64_t)(0ULL - (g2 >> 2));
  uint64_t h0 = st->h0 ^ ((st->h0 ^ g0) & mask);
  uint64_t h1 = st->h1 ^ ((st->h1 ^ g1) & mask);
  uint64_t t0 = h0 + st->pad0;
  uint64_t c = (t0 < h0) ? 1ULL : 0ULL;
  uint64_t t1 = h1 + st->pad1 + c;
  store_le64(tag, t0);
  store_le64(tag + 8, t1);
}

static void ref_aead_seal_64(const uint8_t key[32], const uint8_t nonce[12],
                             const uint8_t* aad, size_t aadLen,
                             const uint8_t* pt, size_t ptLen,
                             uint8_t* ct, uint8_t tag[16]) {
  uint8_t otk[64];
  ref_chacha20_block(key, 0u, nonce, otk);
  ref_chacha20_xor(key, 1u, nonce, pt, ct, ptLen);
  RefPoly64 st; ref_poly64_init(&st, otk);
  ref_poly64_update(&st, aad, aadLen, 1);
  ref_poly64_update(&st, ct, ptLen, 1);
  ref_poly64_block(&st, (uint64_t)aadLen, (uint64_t)ptLen, 1ULL);
  ref_poly64_finish(&st, tag);
}

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static int parse_hex(const char* hex, uint8_t* out, size_t maxOut, size_t* outLen) {
  size_t len = strlen(hex);
  if (len % 2 != 0 || len / 2 > maxOut) return -1;
  for (size_t i = 0; i < len / 2; i++) {
    int hi = hex_nibble(hex[2 * i]), lo = hex_nibble(hex[2 * i + 1]);
    if (hi < 0 || lo < 0) return -1;
    out[i] = (uint8_t)((hi << 4) | lo);
  }
  if (outLen) *outLen = len / 2;
  return 0;
}

static void print_hex(const uint8_t* buf, size_t len) {
  for (size_t i = 0; i < len; i++) printf("%02x", buf[i]);
}

static void print_safe_ascii(const uint8_t* buf, size_t len) {
  for (size_t i = 0; i < len; i++) {
    if (buf[i] >= 0x20 && buf[i] <= 0x7E) putchar((int)buf[i]);
    else printf("\\x%02x", buf[i]);
  }
}

/* ============================================================================
 * Loaded Native Tant Library Wrapper
 * ============================================================================ */
typedef struct {
  LibHandle              lib;
  tant_cpu_features_fn   cpu;
  tant_chacha20_block_fn block;
  tant_chacha20_xor_fn   cxor;
  tant_poly1305_mac_fn   poly;
  tant_aead_seal_fn      seal;
  tant_aead_open_fn      open;
} TantCrypto;

static int load_tant_crypto(TantCrypto* tc, const char* path) {
  memset(tc, 0, sizeof(*tc));
  tc->lib = lib_open(path);
  if (!tc->lib) { fprintf(stderr, "ERROR: Failed to load native library: %s\n", path); return -1; }
  if (lib_load_sym(tc->lib, "tant_cpu_features",   &tc->cpu,   sizeof(tc->cpu))   != 0 ||
      lib_load_sym(tc->lib, "tant_chacha20_block", &tc->block, sizeof(tc->block)) != 0 ||
      lib_load_sym(tc->lib, "tant_chacha20_xor",   &tc->cxor,  sizeof(tc->cxor))  != 0 ||
      lib_load_sym(tc->lib, "tant_poly1305_mac",   &tc->poly,  sizeof(tc->poly))  != 0 ||
      lib_load_sym(tc->lib, "tant_aead_seal",      &tc->seal,  sizeof(tc->seal))  != 0 ||
      lib_load_sym(tc->lib, "tant_aead_open",      &tc->open,  sizeof(tc->open))  != 0) {
    fprintf(stderr, "ERROR: Missing expected RFC 8439 / CPUID exports in %s\n", path);
    lib_close(tc->lib);
    return -1;
  }
  return 0;
}

#if (defined(__GNUC__) || defined(__clang__)) && defined(__x86_64__)
__attribute__((target("avx512f")))
static int check_zmm_scrubbed_after_xor(const TantCrypto* tc) {
  uint8_t key[32], nonce[12], src[1024], dst[1024];
  uint8_t zbuf[22 * 64];
  for (size_t i = 0; i < 32; i++) key[i] = (uint8_t)(0x11u + i);
  for (size_t i = 0; i < 12; i++) nonce[i] = (uint8_t)(0x22u + i);
  memset(src, 0, sizeof(src));
  memset(dst, 0xCC, sizeof(dst));
  memset(zbuf, 0xFF, sizeof(zbuf));
  if (tc->cxor(key, 1u, nonce, src, dst, 1024u) != TANT_OK) return 0;
  __asm__ volatile (
    "vmovdqu32 %%zmm0,  0*64(%0)\n\t"
    "vmovdqu32 %%zmm1,  1*64(%0)\n\t"
    "vmovdqu32 %%zmm2,  2*64(%0)\n\t"
    "vmovdqu32 %%zmm3,  3*64(%0)\n\t"
    "vmovdqu32 %%zmm4,  4*64(%0)\n\t"
    "vmovdqu32 %%zmm5,  5*64(%0)\n\t"
    "vmovdqu32 %%zmm16, 6*64(%0)\n\t"
    "vmovdqu32 %%zmm17, 7*64(%0)\n\t"
    "vmovdqu32 %%zmm18, 8*64(%0)\n\t"
    "vmovdqu32 %%zmm19, 9*64(%0)\n\t"
    "vmovdqu32 %%zmm20, 10*64(%0)\n\t"
    "vmovdqu32 %%zmm21, 11*64(%0)\n\t"
    "vmovdqu32 %%zmm22, 12*64(%0)\n\t"
    "vmovdqu32 %%zmm23, 13*64(%0)\n\t"
    "vmovdqu32 %%zmm24, 14*64(%0)\n\t"
    "vmovdqu32 %%zmm25, 15*64(%0)\n\t"
    "vmovdqu32 %%zmm26, 16*64(%0)\n\t"
    "vmovdqu32 %%zmm27, 17*64(%0)\n\t"
    "vmovdqu32 %%zmm28, 18*64(%0)\n\t"
    "vmovdqu32 %%zmm29, 19*64(%0)\n\t"
    "vmovdqu32 %%zmm30, 20*64(%0)\n\t"
    "vmovdqu32 %%zmm31, 21*64(%0)\n\t"
    "vzeroupper\n\t"
    :
    : "r"(zbuf)
    : "memory"
  );
  for (size_t i = 0; i < sizeof(zbuf); i++) {
    if (zbuf[i] != 0) return 0;
  }
  return 1;
}
#endif

#ifdef _WIN32
static int verify_win64_unwind_for_addr(DWORD64 fnAddr, DWORD64* outCodeCount) {
  DWORD64 imgBase = 0;
  PRUNTIME_FUNCTION rf = RtlLookupFunctionEntry(fnAddr, &imgBase, NULL);
  if (!rf || imgBase == 0) return 0;
  const uint8_t* xdata = (const uint8_t*)(uintptr_t)(imgBase + rf->UnwindData);
  uint8_t verFlags = xdata[0];
  uint8_t prologSz = xdata[1];
  uint8_t cntCodes = xdata[2];
  if (outCodeCount) *outCodeCount = cntCodes;
  if ((verFlags & 7u) != 1u || prologSz < 16u || cntCodes < 9u) return 0;

  /* Simulate post-prologue stack frame and run Microsoft's RtlVirtualUnwind! */
  uint64_t fakeStack[256];
  memset(fakeStack, 0, sizeof(fakeStack));
  const uint64_t sentRip = 0x00007FF7AABBCCDDULL;
  const uint64_t sentRbx = 0x1111111100000001ULL;
  const uint64_t sentRbp = 0x2222222200000002ULL;
  const uint64_t sentRdi = 0x3333333300000003ULL;
  const uint64_t sentRsi = 0x4444444400000004ULL;
  const uint64_t sentR12 = 0x5555555500000005ULL;
  const uint64_t sentR13 = 0x6666666600000006ULL;
  const uint64_t sentR14 = 0x7777777700000007ULL;
  const uint64_t sentR15 = 0x8888888800000008ULL;

  /* Decode allocBytes from first UNWIND_CODE at xdata+4 */
  uint8_t op0 = xdata[5] & 0x0Fu;
  uint8_t info0 = (xdata[5] >> 4) & 0x0Fu;
  size_t allocQwords = 0;
  if (op0 == 2u) {
    allocQwords = (size_t)info0 + 1u;
  } else if (op0 == 1u && info0 == 0u) {
    allocQwords = (size_t)((uint16_t)xdata[6] | ((uint16_t)xdata[7] << 8));
  } else {
    return 0;
  }
  if (allocQwords + 10u >= 256u) return 0;
  /* Reverse push order on stack above RSP + frameBytes: r15, r14, r13, r12, rsi, rdi, rbp, rbx, retAddr */
  fakeStack[allocQwords + 0] = sentR15;
  fakeStack[allocQwords + 1] = sentR14;
  fakeStack[allocQwords + 2] = sentR13;
  fakeStack[allocQwords + 3] = sentR12;
  fakeStack[allocQwords + 4] = sentRsi;
  fakeStack[allocQwords + 5] = sentRdi;
  fakeStack[allocQwords + 6] = sentRbp;
  fakeStack[allocQwords + 7] = sentRbx;
  fakeStack[allocQwords + 8] = sentRip;

  CONTEXT ctx;
  memset(&ctx, 0, sizeof(ctx));
  ctx.Rip = imgBase + rf->BeginAddress + prologSz;
  ctx.Rsp = (DWORD64)(uintptr_t)&fakeStack[0];
  ctx.Rbx = 0xDEAD0001ULL; ctx.Rbp = 0xDEAD0002ULL;
  ctx.Rdi = 0xDEAD0003ULL; ctx.Rsi = 0xDEAD0004ULL;
  ctx.R12 = 0xDEAD0005ULL; ctx.R13 = 0xDEAD0006ULL;
  ctx.R14 = 0xDEAD0007ULL; ctx.R15 = 0xDEAD0008ULL;

  PVOID handlerData = NULL;
  DWORD64 establisher = 0;
  RtlVirtualUnwind(UNW_FLAG_NHANDLER, imgBase, ctx.Rip, rf, &ctx, &handlerData, &establisher, NULL);

  DWORD64 expRsp = (DWORD64)(uintptr_t)&fakeStack[allocQwords + 9];
  return (ctx.Rip == sentRip && ctx.Rsp == expRsp &&
          ctx.Rbx == sentRbx && ctx.Rbp == sentRbp &&
          ctx.Rdi == sentRdi && ctx.Rsi == sentRsi &&
          ctx.R12 == sentR12 && ctx.R13 == sentR13 &&
          ctx.R14 == sentR14 && ctx.R15 == sentR15);
}
#endif

/* ============================================================================
 * Comprehensive 9-Suite RFC 8439 + Audit-Hardening Verification Suite
 * ============================================================================ */
static int run_verify_suite(const TantCrypto* tc) {
  int fails = 0;
  printf("==============================================================================\n");
  printf("TANT-093 AUDIT-HARDENED RFC 8439 CHACHA20-POLY1305 9-SUITE VERIFICATION\n");
  printf("==============================================================================\n");

  /* 1. RFC 8439 Section 2.3.2 ChaCha20 Block */
  {
    uint8_t key[32]; for (size_t i = 0; i < 32; i++) key[i] = (uint8_t)i;
    const uint8_t nonce[12] = {0x00,0x00,0x00,0x09,0x00,0x00,0x00,0x4a,0x00,0x00,0x00,0x00};
    const uint8_t exp[64] = {
      0x10,0xf1,0xe7,0xe4,0xd1,0x3b,0x59,0x15,0x50,0x0f,0xdd,0x1f,0xa3,0x20,0x71,0xc4,
      0xc7,0xd1,0xf4,0xc7,0x33,0xc0,0x68,0x03,0x04,0x22,0xaa,0x9a,0xc3,0xd4,0x6c,0x4e,
      0xd2,0x82,0x64,0x46,0x07,0x9f,0xaa,0x09,0x14,0xc2,0xd7,0x05,0xd9,0x8b,0x02,0xa2,
      0xb5,0x12,0x9c,0xd1,0xde,0x16,0x4e,0xb9,0xcb,0xd0,0x83,0xe8,0xa2,0x50,0x3c,0x4e
    };
    uint8_t out[64] = {0};
    uint64_t rc = tc->block(key, 1u, nonce, out);
    int ok = (rc == TANT_OK && memcmp(out, exp, 64) == 0);
    printf("  [1/9] RFC 8439 Sec 2.3.2 ChaCha20 Block (64 B)        : %s\n", ok ? "PASS" : "FAIL");
    if (!ok) fails++;
  }

  /* 2. RFC 8439 Section 2.5.2 Poly1305 MAC */
  {
    const uint8_t key[32] = {
      0x85,0xd6,0xbe,0x78,0x57,0x55,0x6d,0x33,0x7f,0x44,0x52,0xfe,0x42,0xd5,0x06,0xa8,
      0x01,0x03,0x80,0x8a,0xfb,0x0d,0xb2,0xfd,0x4a,0xbf,0xf6,0xaf,0x41,0x49,0xf5,0x1b
    };
    const char* msg = "Cryptographic Forum Research Group";
    const uint8_t exp[16] = {
      0xa8,0x06,0x1d,0xc1,0x30,0x51,0x36,0xc6,0xc2,0x2b,0x8b,0xaf,0x0c,0x01,0x27,0xa9
    };
    uint8_t tag[16] = {0};
    uint64_t rc = tc->poly(key, (const uint8_t*)msg, 34u, tag);
    int ok = (rc == TANT_OK && memcmp(tag, exp, 16) == 0);
    printf("  [2/9] RFC 8439 Sec 2.5.2 Poly1305 MAC (34 B)          : %s (tag=", ok ? "PASS" : "FAIL");
    print_hex(tag, 16); printf(")\n");
    if (!ok) fails++;
  }

  /* 3. RFC 8439 Section 2.8.2 Full AEAD Seal + Open (Sunscreen 114 B + 12 B AAD) */
  const uint8_t aeadKey[32] = {
    0x80,0x81,0x82,0x83,0x84,0x85,0x86,0x87,0x88,0x89,0x8a,0x8b,0x8c,0x8d,0x8e,0x8f,
    0x90,0x91,0x92,0x93,0x94,0x95,0x96,0x97,0x98,0x99,0x9a,0x9b,0x9c,0x9d,0x9e,0x9f
  };
  const uint8_t aeadNonce[12] = {0x07,0x00,0x00,0x00,0x40,0x41,0x42,0x43,0x44,0x45,0x46,0x47};
  const uint8_t aeadAad[12]   = {0x50,0x51,0x52,0x53,0xc0,0xc1,0xc2,0xc3,0xc4,0xc5,0xc6,0xc7};
  const char* aeadPtStr =
    "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
  const uint8_t expCt[114] = {
    0xd3,0x1a,0x8d,0x34,0x64,0x8e,0x60,0xdb,0x7b,0x86,0xaf,0xbc,0x53,0xef,0x7e,0xc2,
    0xa4,0xad,0xed,0x51,0x29,0x6e,0x08,0xfe,0xa9,0xe2,0xb5,0xa7,0x36,0xee,0x62,0xd6,
    0x3d,0xbe,0xa4,0x5e,0x8c,0xa9,0x67,0x12,0x82,0xfa,0xfb,0x69,0xda,0x92,0x72,0x8b,
    0x1a,0x71,0xde,0x0a,0x9e,0x06,0x0b,0x29,0x05,0xd6,0xa5,0xb6,0x7e,0xcd,0x3b,0x36,
    0x92,0xdd,0xbd,0x7f,0x2d,0x77,0x8b,0x8c,0x98,0x03,0xae,0xe3,0x28,0x09,0x1b,0x58,
    0xfa,0xb3,0x24,0xe4,0xfa,0xd6,0x75,0x94,0x55,0x85,0x80,0x8b,0x48,0x31,0xd7,0xbc,
    0x3f,0xf4,0xde,0xf0,0x8e,0x4b,0x7a,0x9d,0xe5,0x76,0xd2,0x65,0x86,0xce,0xc6,0x4b,
    0x61,0x16
  };
  const uint8_t expTag[16] = {
    0x1a,0xe1,0x0b,0x59,0x4f,0x09,0xe2,0x6a,0x7e,0x90,0x2e,0xcb,0xd0,0x60,0x06,0x91
  };
  uint8_t ct114[114] = {0}, tag114[16] = {0}, dec114[114] = {0};
  {
    uint64_t rc1 = tc->seal(aeadKey, aeadNonce, aeadAad, 12u, (const uint8_t*)aeadPtStr, 114u, ct114, tag114);
    uint64_t rc2 = tc->open(aeadKey, aeadNonce, aeadAad, 12u, ct114, 114u, tag114, dec114);
    int ok = (rc1 == TANT_OK && rc2 == TANT_OK && memcmp(ct114, expCt, 114) == 0 &&
              memcmp(tag114, expTag, 16) == 0 && memcmp(dec114, aeadPtStr, 114) == 0);
    printf("  [3/9] RFC 8439 Sec 2.8.2 AEAD Seal & Open (114 B)     : %s (tag=", ok ? "PASS" : "FAIL");
    print_hex(tag114, 16); printf(")\n");
    if (!ok) fails++;
  }

  /* 4. Differential Audit vs Clean-Room Radix-2^26 & Radix-2^64 Oracles across AVX-512 & Scalar Boundaries */
  {
    const size_t testLens[] = {
      0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129,
      1023, 1024, 1025, 1087, 1088, 1089, 2047, 2048, 2049, 4096, 16384, 65536
    };
    const size_t aadLens[] = {0, 1, 15, 16, 17, 33};
    int nCases = 0, diffFails = 0;
    uint8_t* pt   = (uint8_t*)malloc(65536);
    uint8_t* ctT  = (uint8_t*)malloc(65536);
    uint8_t* ctR  = (uint8_t*)malloc(65536);
    uint8_t* dec  = (uint8_t*)malloc(65536);
    if (!pt || !ctT || !ctR || !dec) {
      fprintf(stderr, "ERROR: malloc failed in suite 4\n");
      free(pt); free(ctT); free(ctR); free(dec);
      return 1;
    }
    uint8_t aad[64];
    for (size_t i = 0; i < 65536; i++) pt[i] = (uint8_t)((i * 131u + 17u) & 0xFFu);
    for (size_t i = 0; i < 64; i++)    aad[i] = (uint8_t)((i * 73u + 5u) & 0xFFu);

    for (size_t li = 0; li < sizeof(testLens)/sizeof(testLens[0]); li++) {
      for (size_t ai = 0; ai < sizeof(aadLens)/sizeof(aadLens[0]); ai++) {
        size_t L = testLens[li], A = aadLens[ai];
        uint8_t k[32], n[12], tagT[16], tagR[16], tagR64[16];
        for (size_t j = 0; j < 32; j++) k[j] = (uint8_t)((li * 29u + ai * 7u + j * 11u) & 0xFFu);
        for (size_t j = 0; j < 12; j++) n[j] = (uint8_t)((li * 13u + ai * 3u + j * 5u) & 0xFFu);
        ref_aead_seal_26(k, n, aad, A, pt, L, ctR, tagR);
        ref_aead_seal_64(k, n, aad, A, pt, L, dec, tagR64);
        uint64_t r1 = tc->seal(k, n, aad, (uint64_t)A, pt, (uint64_t)L, ctT, tagT);
        uint64_t r2 = tc->open(k, n, aad, (uint64_t)A, ctT, (uint64_t)L, tagT, dec);
        if (r1 != TANT_OK || r2 != TANT_OK ||
            (L > 0 && memcmp(ctT, ctR, L) != 0) ||
            memcmp(tagT, tagR, 16) != 0 || memcmp(tagR, tagR64, 16) != 0 ||
            (L > 0 && memcmp(dec, pt, L) != 0)) {
          diffFails++;
        }
        nCases++;
      }
    }
    /* In-place seal (pt==ct) and in-place open (ct==ptOut) on 2,500 B */
    {
      size_t L = 2500;
      uint8_t tagIp[16], tagRef[16];
      memcpy(ctT, pt, L);
      ref_aead_seal_26(aeadKey, aeadNonce, aad, 19, pt, L, ctR, tagRef);
      uint64_t r1 = tc->seal(aeadKey, aeadNonce, aad, 19u, ctT, (uint64_t)L, ctT, tagIp);
      int okCt = (r1 == TANT_OK && memcmp(ctT, ctR, L) == 0 && memcmp(tagIp, tagRef, 16) == 0);
      uint64_t r2 = tc->open(aeadKey, aeadNonce, aad, 19u, ctT, (uint64_t)L, tagIp, ctT);
      int okPt = (r2 == TANT_OK && memcmp(ctT, pt, L) == 0);
      if (!okCt || !okPt) diffFails++;
      nCases++;
    }
    free(pt); free(ctT); free(ctR); free(dec);
    printf("  [4/9] Differential AVX-512/Scalar/In-Place Audit      : %s (%d/%d cases, 0 byte diffs)\n",
           diffFails == 0 ? "PASS" : "FAIL", nCases - diffFails, nCases);
    if (diffFails != 0) fails++;
  }

  /* 5. Exhaustive 1,488 Single-Bit Adversarial Tamper Suite (114 B scalar path) */
  {
    int totalAttacks = 0, rejectedAndZeroed = 0;
    uint8_t kMut[32], nMut[12], aMut[12], cMut[114], tMut[16], out[114];
    uint8_t zeros114[114]; memset(zeros114, 0, sizeof(zeros114));

    #define RUN_ATTACK() do { \
      memset(out, 0xAA, 114); \
      uint64_t rc_ = tc->open(kMut, nMut, aMut, 12u, cMut, 114u, tMut, out); \
      totalAttacks++; \
      if (rc_ == TANT_ERR_AUTH_FAILED && memcmp(out, zeros114, 114) == 0) rejectedAndZeroed++; \
    } while (0)

    for (size_t b = 0; b < 32u * 8u; b++) {
      memcpy(kMut, aeadKey, 32); memcpy(nMut, aeadNonce, 12); memcpy(aMut, aeadAad, 12);
      memcpy(cMut, expCt, 114); memcpy(tMut, expTag, 16);
      kMut[b / 8u] ^= (uint8_t)(1u << (b % 8u)); RUN_ATTACK();
    }
    for (size_t b = 0; b < 12u * 8u; b++) {
      memcpy(kMut, aeadKey, 32); memcpy(nMut, aeadNonce, 12); memcpy(aMut, aeadAad, 12);
      memcpy(cMut, expCt, 114); memcpy(tMut, expTag, 16);
      nMut[b / 8u] ^= (uint8_t)(1u << (b % 8u)); RUN_ATTACK();
    }
    for (size_t b = 0; b < 12u * 8u; b++) {
      memcpy(kMut, aeadKey, 32); memcpy(nMut, aeadNonce, 12); memcpy(aMut, aeadAad, 12);
      memcpy(cMut, expCt, 114); memcpy(tMut, expTag, 16);
      aMut[b / 8u] ^= (uint8_t)(1u << (b % 8u)); RUN_ATTACK();
    }
    for (size_t b = 0; b < 114u * 8u; b++) {
      memcpy(kMut, aeadKey, 32); memcpy(nMut, aeadNonce, 12); memcpy(aMut, aeadAad, 12);
      memcpy(cMut, expCt, 114); memcpy(tMut, expTag, 16);
      cMut[b / 8u] ^= (uint8_t)(1u << (b % 8u)); RUN_ATTACK();
    }
    for (size_t b = 0; b < 16u * 8u; b++) {
      memcpy(kMut, aeadKey, 32); memcpy(nMut, aeadNonce, 12); memcpy(aMut, aeadAad, 12);
      memcpy(cMut, expCt, 114); memcpy(tMut, expTag, 16);
      tMut[b / 8u] ^= (uint8_t)(1u << (b % 8u)); RUN_ATTACK();
    }
    #undef RUN_ATTACK

    int ok = (rejectedAndZeroed == totalAttacks);
    printf("  [5/9] Exhaustive 1-Bit Tamper Suite (114 B Scalar)    : %s (%d/%d rejected & zeroized)\n",
           ok ? "PASS" : "FAIL", rejectedAndZeroed, totalAttacks);
    if (!ok) fails++;
  }

  /* 6. Poly1305 Carry-Stress Adversarial Vectors */
  {
    int polyFails = 0;
    uint8_t kFF[32], mFF[257], tagT[16], tagR[16];
    memset(kFF, 0xFF, 32); memset(mFF, 0xFF, 257);
    const size_t pLens[] = {0, 1, 15, 16, 17, 32, 64, 128, 255, 256, 257};
    for (size_t i = 0; i < sizeof(pLens)/sizeof(pLens[0]); i++) {
      RefPoly26 st; ref_poly26_init(&st, kFF);
      ref_poly26_update(&st, mFF, pLens[i], 0);
      ref_poly26_finish(&st, tagR);
      uint64_t rc = tc->poly(kFF, mFF, (uint64_t)pLens[i], tagT);
      if (rc != TANT_OK || memcmp(tagT, tagR, 16) != 0) polyFails++;
    }
    printf("  [6/9] Poly1305 All-0xFF Carry-Overflow Stress (11 len): %s\n", polyFails == 0 ? "PASS" : "FAIL");
    if (polyFails != 0) fails++;
  }

  /* 7. AVX-512 Path (>= 1 KiB) + 0 B Tamper & 64-Byte Guard Canary Suite (closes M6!) */
  {
    const size_t lens[] = {0, 1024, 1088, 2048, 2500};
    int tCases = 0, tPass = 0;
    uint8_t* ptBuf  = (uint8_t*)malloc(2560);
    uint8_t* ctBuf  = (uint8_t*)malloc(2560);
    uint8_t* outAll = (uint8_t*)malloc(2560 + 128);
    if (!ptBuf || !ctBuf || !outAll) {
      fprintf(stderr, "ERROR: malloc failed in suite 7\n");
      free(ptBuf); free(ctBuf); free(outAll);
      return 1;
    }
    for (size_t i = 0; i < 2560; i++) ptBuf[i] = (uint8_t)((i * 53u + 9u) & 0xFFu);
    uint8_t canary[64]; memset(canary, 0x5A, 64);

    for (size_t li = 0; li < sizeof(lens)/sizeof(lens[0]); li++) {
      size_t L = lens[li];
      uint8_t tag[16], badTag[16];
      uint64_t rS = tc->seal(aeadKey, aeadNonce, aeadAad, 12u, ptBuf, (uint64_t)L, ctBuf, tag);
      memcpy(badTag, tag, 16); badTag[li % 16u] ^= 0x80u;

      /* Place 64-byte guard canaries before & after pt_out, pre-fill pt_out with 0xCC */
      memcpy(outAll, canary, 64);
      if (L > 0) memset(outAll + 64, 0xCC, L);
      memcpy(outAll + 64 + L, canary, 64);

      uint64_t rBad = tc->open(aeadKey, aeadNonce, aeadAad, 12u, ctBuf, (uint64_t)L, badTag, outAll + 64);
      int zeroOk = 1;
      for (size_t j = 0; j < L; j++) if (outAll[64 + j] != 0) zeroOk = 0;
      int canOk = (memcmp(outAll, canary, 64) == 0 && memcmp(outAll + 64 + L, canary, 64) == 0);
      tCases++;
      if (rS == TANT_OK && rBad == TANT_ERR_AUTH_FAILED && zeroOk && canOk) tPass++;

      /* Flip a ciphertext byte in the middle of the AVX-512 payload as well */
      if (L > 0) {
        ctBuf[L / 2] ^= 0x01u;
        memset(outAll + 64, 0xDD, L);
        uint64_t rCtBad = tc->open(aeadKey, aeadNonce, aeadAad, 12u, ctBuf, (uint64_t)L, tag, outAll + 64);
        int z2 = 1; for (size_t j = 0; j < L; j++) if (outAll[64 + j] != 0) z2 = 0;
        int c2 = (memcmp(outAll, canary, 64) == 0 && memcmp(outAll + 64 + L, canary, 64) == 0);
        tCases++;
        if (rCtBad == TANT_ERR_AUTH_FAILED && z2 && c2) tPass++;
      }
    }
    free(ptBuf); free(ctBuf); free(outAll);
    int ok = (tPass == tCases);
    printf("  [7/9] AVX-512 (0/1024/1088/2048/2500 B) Tamper+Canary : %s (%d/%d cases)\n",
           ok ? "PASS" : "FAIL", tPass, tCases);
    if (!ok) fails++;
  }

  /* 8. Runtime Safety Contracts: CPUID (H1), Counter Overflow (M1), NULL (M4), Overlap (M2) */
  {
    int sFails = 0;
    uint64_t feats = tc->cpu();
    uint8_t buf[2560];
    uint8_t tag[16];
    memset(buf, 0x33, sizeof(buf));

    /* M1: ChaCha20 32-bit counter wraparound rejected with rc = 2 */
    if (tc->cxor(aeadKey, 0xFFFFFFF0u, aeadNonce, buf, buf, 2113u) != TANT_ERR_COUNTER_OVERFLOW) sFails++;
    /* Exact boundary counter = 0xFFFFFFFF, len = 64 -> 1 block (0xFFFFFFFF + 1 = 2^32) is ALLOWED! */
    if (tc->cxor(aeadKey, 0xFFFFFFFFu, aeadNonce, buf, buf, 64u) != TANT_OK) sFails++;
    /* counter = 0xFFFFFFFF, len = 65 -> 2 blocks wraps to 0 -> REJECTED with rc = 2! */
    if (tc->cxor(aeadKey, 0xFFFFFFFFu, aeadNonce, buf, buf, 65u) != TANT_ERR_COUNTER_OVERFLOW) sFails++;
    /* AEAD > 256 GiB cap rejected with rc = 2 */
    if (tc->seal(aeadKey, aeadNonce, aeadAad, 12u, buf, TANT_MAX_AEAD_BYTES + 1ULL, buf, tag) != TANT_ERR_COUNTER_OVERFLOW) sFails++;
    if (tc->open(aeadKey, aeadNonce, aeadAad, 12u, buf, TANT_MAX_AEAD_BYTES + 1ULL, tag, buf) != TANT_ERR_COUNTER_OVERFLOW) sFails++;

    /* M4: NULL pointer checks -> rc = 3; NULL with len = 0 -> rc = 0 */
    if (tc->block(NULL, 1u, aeadNonce, buf) != TANT_ERR_NULL_POINTER) sFails++;
    if (tc->cxor(aeadKey, 1u, aeadNonce, NULL, buf, 64u) != TANT_ERR_NULL_POINTER) sFails++;
    if (tc->cxor(aeadKey, 1u, aeadNonce, NULL, NULL, 0u) != TANT_OK) sFails++;
    if (tc->poly(aeadKey, NULL, 0u, tag) != TANT_OK) sFails++;
    if (tc->poly(aeadKey, NULL, 16u, tag) != TANT_ERR_NULL_POINTER) sFails++;
    if (tc->seal(aeadKey, aeadNonce, NULL, 0u, NULL, 0u, NULL, tag) != TANT_OK) sFails++;
    if (tc->open(aeadKey, aeadNonce, NULL, 0u, NULL, 0u, tag, NULL) != TANT_OK) sFails++;
    if (tc->seal(NULL, aeadNonce, NULL, 0u, NULL, 0u, NULL, tag) != TANT_ERR_NULL_POINTER) sFails++;
    if (tc->open(aeadKey, aeadNonce, aeadAad, 12u, NULL, 16u, tag, buf) != TANT_ERR_NULL_POINTER) sFails++;

    /* M2 + R1 + R2 + R3: ALL partial & metadata overlaps rejected with rc = 4; exact in-place & pt_out==tag allowed */
    if (tc->cxor(aeadKey, 1u, aeadNonce, buf, buf + 1, 64u) != TANT_ERR_OVERLAP) sFails++;
    if (tc->cxor(aeadKey, 1u, aeadNonce, buf, buf + 64, 128u) != TANT_ERR_OVERLAP) sFails++;
    if (tc->cxor(aeadKey, 1u, aeadNonce, buf + 1, buf, 1024u) != TANT_ERR_OVERLAP) sFails++;
    if (tc->cxor(aeadKey, 1u, aeadNonce, buf, buf + 256, 1024u) != TANT_ERR_OVERLAP) sFails++;
    /* R1: tant_chacha20_xor dst overlapping key32 or nonce12 */
    if (tc->cxor(buf, 1u, aeadNonce, buf + 256, buf, 128u) != TANT_ERR_OVERLAP) sFails++;
    if (tc->cxor(buf, 1u, aeadNonce, buf + 256, buf, 1088u) != TANT_ERR_OVERLAP) sFails++;
    if (tc->cxor(aeadKey, 1u, buf, buf + 256, buf, 1088u) != TANT_ERR_OVERLAP) sFails++;
    if (tc->cxor(buf + 16, 1u, aeadNonce, buf + 256, buf, 32u) != TANT_ERR_OVERLAP) sFails++;
    /* M2: tant_aead_seal ct overlaps */
    if (tc->seal(aeadKey, aeadNonce, buf, 16u, buf + 64, 64u, buf, tag) != TANT_ERR_OVERLAP) sFails++; /* ct == aad */
    if (tc->seal(buf, aeadNonce, aeadAad, 12u, buf + 64, 1088u, buf, tag) != TANT_ERR_OVERLAP) sFails++; /* ct == key */
    if (tc->seal(aeadKey, aeadNonce, aeadAad, 12u, buf, 128u, buf + 1, tag) != TANT_ERR_OVERLAP) sFails++; /* partial pt/ct */
    /* R2: tant_aead_seal tag16 overlapping key32, nonce12, aad, or pt */
    if (tc->seal(buf, aeadNonce, aeadAad, 12u, buf + 64, 114u, buf + 256, buf) != TANT_ERR_OVERLAP) sFails++; /* tag == key */
    if (tc->seal(aeadKey, buf, aeadAad, 12u, buf + 64, 114u, buf + 256, buf) != TANT_ERR_OVERLAP) sFails++; /* tag == nonce */
    if (tc->seal(aeadKey, aeadNonce, buf, 12u, buf + 64, 114u, buf + 256, buf) != TANT_ERR_OVERLAP) sFails++; /* tag == aad */
    if (tc->seal(aeadKey, aeadNonce, aeadAad, 12u, buf, 114u, buf + 256, buf) != TANT_ERR_OVERLAP) sFails++; /* tag == pt */
    /* M2 + R3: tant_aead_open overlaps (including partial pt_out vs expected_tag16) */
    if (tc->open(aeadKey, aeadNonce, buf, 16u, buf + 64, 64u, tag, buf) != TANT_ERR_OVERLAP) sFails++; /* ptOut == aad */
    if (tc->open(aeadKey, aeadNonce, aeadAad, 12u, buf, 128u, tag, buf + 1) != TANT_ERR_OVERLAP) sFails++; /* partial ct/ptOut */
    if (tc->open(aeadKey, aeadNonce, aeadAad, 12u, buf + 256, 32u, buf, buf + 1) != TANT_ERR_OVERLAP) sFails++; /* partial ptOut/tag */
    if (tc->open(aeadKey, aeadNonce, aeadAad, 12u, buf + 256, 32u, buf + 1, buf) != TANT_ERR_OVERLAP) sFails++; /* partial tag/ptOut */
    /* Exact pt_out == expected_tag16 must STILL succeed! */
    {
      uint8_t pt16[16], ct16[16], tagOver[16];
      for (size_t i = 0; i < 16; i++) pt16[i] = (uint8_t)(0x40u + i);
      if (tc->seal(aeadKey, aeadNonce, aeadAad, 12u, pt16, 16u, ct16, tagOver) != TANT_OK) sFails++;
      if (tc->open(aeadKey, aeadNonce, aeadAad, 12u, ct16, 16u, tagOver, tagOver) != TANT_OK) sFails++;
      if (memcmp(tagOver, pt16, 16) != 0) sFails++;
    }

    printf("  [8/9] Safety Contracts (CPUID=%llu, Ovf/NULL/Overlap)    : %s\n",
           (unsigned long long)feats, sFails == 0 ? "PASS" : "FAIL");
    if (sFails != 0) fails++;
  }

  /* 9. Win64 ABI Unwind (H3: RtlLookupFunctionEntry + RtlVirtualUnwind) & ZMM Scrubbing (M3) */
  {
    int abiFails = 0;
    const char* extraNote = "";
#ifdef _WIN32
    DWORD64 cCpu = 0, cBlk = 0, cXor = 0, cPoly = 0, cSeal = 0, cOpen = 0;
    DWORD64 aCpu = 0, aBlk = 0, aXor = 0, aPoly = 0, aSeal = 0, aOpen = 0;
    memcpy(&aCpu,  &tc->cpu,   sizeof(aCpu));
    memcpy(&aBlk,  &tc->block, sizeof(aBlk));
    memcpy(&aXor,  &tc->cxor,  sizeof(aXor));
    memcpy(&aPoly, &tc->poly,  sizeof(aPoly));
    memcpy(&aSeal, &tc->seal,  sizeof(aSeal));
    memcpy(&aOpen, &tc->open,  sizeof(aOpen));
    if (!verify_win64_unwind_for_addr(aCpu,  &cCpu))  abiFails++;
    if (!verify_win64_unwind_for_addr(aBlk,  &cBlk))  abiFails++;
    if (!verify_win64_unwind_for_addr(aXor,  &cXor))  abiFails++;
    if (!verify_win64_unwind_for_addr(aPoly, &cPoly)) abiFails++;
    if (!verify_win64_unwind_for_addr(aSeal, &cSeal)) abiFails++;
    if (!verify_win64_unwind_for_addr(aOpen, &cOpen)) abiFails++;

    /* Walk EVERY .pdata entry in the DLL to confirm ALL 9 functions (6 exported + 3 internal) unwind! */
    int pdataEntries = 0, pdataPass = 0;
    const uint8_t* base = (const uint8_t*)tc->lib;
    const IMAGE_DOS_HEADER* dos = (const IMAGE_DOS_HEADER*)base;
    const IMAGE_NT_HEADERS64* nt = (const IMAGE_NT_HEADERS64*)(base + dos->e_lfanew);
    const IMAGE_DATA_DIRECTORY* excDir = &nt->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_EXCEPTION];
    if (excDir->VirtualAddress != 0 && excDir->Size >= sizeof(RUNTIME_FUNCTION)) {
      const RUNTIME_FUNCTION* rfs = (const RUNTIME_FUNCTION*)(base + excDir->VirtualAddress);
      size_t nRf = excDir->Size / sizeof(RUNTIME_FUNCTION);
      for (size_t i = 0; i < nRf; i++) {
        if (rfs[i].BeginAddress == 0 && rfs[i].EndAddress == 0) break;
        pdataEntries++;
        DWORD64 cc = 0;
        if (verify_win64_unwind_for_addr((DWORD64)(uintptr_t)(base + rfs[i].BeginAddress), &cc)) {
          pdataPass++;
        }
      }
    }
    if (pdataEntries < 9 || pdataPass != pdataEntries) abiFails++;
    extraNote = "Win64 RtlVirtualUnwind 9/9 fns";
#endif
#if (defined(__GNUC__) || defined(__clang__)) && defined(__x86_64__)
    if ((tc->cpu() & TANT_CPU_FEATURE_AVX512F) != 0) {
      if (!check_zmm_scrubbed_after_xor(tc)) abiFails++;
#ifdef _WIN32
      extraNote = "Win64 RtlVirtualUnwind 9/9 + ZMM0..5/16..31==0";
#else
      extraNote = "Linux ZMM0..5/16..31==0";
#endif
    } else if (extraNote[0] == '\0') {
      extraNote = "non-AVX512 scalar fallback";
    }
#endif
    printf("  [9/9] ABI Unwind & Register Hygiene Audit             : %s (%s)\n",
           abiFails == 0 ? "PASS" : "FAIL", extraNote);
    if (abiFails != 0) fails++;
  }

  printf("==============================================================================\n");
  printf("VERIFICATION VERDICT: %s (fails=%d)\n", fails == 0 ? "ALL_9_SUITES_PASS" : "FAILED", fails);
  printf("==============================================================================\n");
  return fails == 0 ? 0 : 1;
}

/* ============================================================================
 * Native Throughput Benchmark (with volatile barrier & apples-to-apples Radix-2^64 C baseline)
 * ============================================================================ */
static volatile uint8_t g_bench_sink = 0;

static int run_benchmark(const TantCrypto* tc) {
  printf("\n==============================================================================\n");
  printf("TANT-093 THROUGHPUT BENCHMARK (Lean Native Library vs C99 Radix-2^64 Reference)\n");
  printf("==============================================================================\n");
  const size_t sizes[] = {64, 1024, 16384, 65536, 1048576};
  const char*  names[] = {"64 B", "1 KiB", "16 KiB", "64 KiB", "1 MiB"};
  const size_t maxSz = 1048576;
  uint8_t* pt  = (uint8_t*)malloc(maxSz);
  uint8_t* ct  = (uint8_t*)malloc(maxSz);
  uint8_t* dec = (uint8_t*)malloc(maxSz);
  if (!pt || !ct || !dec) {
    fprintf(stderr, "ERROR: malloc failed in benchmark\n");
    free(pt); free(ct); free(dec);
    return 1;
  }
  uint8_t key[32], nonce[12], aad[16], tag[16];
  for (size_t i = 0; i < maxSz; i++) pt[i] = (uint8_t)(i * 37u + 11u);
  for (size_t i = 0; i < 32; i++) key[i] = (uint8_t)(0x80u + i);
  for (size_t i = 0; i < 12; i++) nonce[i] = (uint8_t)(0x40u + i);
  for (size_t i = 0; i < 16; i++) aad[i] = (uint8_t)(0xA0u + i);

  printf("%-8s | %11s | %11s | %11s | %11s | %11s | %7s\n",
         "Payload", "ChaCha20", "Poly1305", "AEAD Seal", "AEAD Open", "C-R64 Seal", "Speedup");
  printf("---------|-------------|-------------|-------------|-------------|-------------|--------\n");

  uint8_t acc = 0;
  for (size_t si = 0; si < 5; si++) {
    size_t sz = sizes[si];
    int iters = (sz <= 1024) ? 40000 : (sz <= 65536 ? 4000 : 250);
    tc->seal(key, nonce, aad, 16u, pt, (uint64_t)sz, ct, tag);
    tc->open(key, nonce, aad, 16u, ct, (uint64_t)sz, tag, dec);
    ref_aead_seal_64(key, nonce, aad, 16u, pt, sz, ct, tag);

    double t0 = now_sec();
    for (int i = 0; i < iters; i++) {
      tc->cxor(key, 1u, nonce, pt, ct, (uint64_t)sz);
      acc ^= ct[0];
    }
    double dtXor = now_sec() - t0;

    t0 = now_sec();
    for (int i = 0; i < iters; i++) {
      tc->poly(key, ct, (uint64_t)sz, tag);
      acc ^= tag[0];
    }
    double dtPoly = now_sec() - t0;

    t0 = now_sec();
    for (int i = 0; i < iters; i++) {
      tc->seal(key, nonce, aad, 16u, pt, (uint64_t)sz, ct, tag);
      acc ^= tag[0];
    }
    double dtSeal = now_sec() - t0;

    t0 = now_sec();
    for (int i = 0; i < iters; i++) {
      tc->open(key, nonce, aad, 16u, ct, (uint64_t)sz, tag, dec);
      acc ^= dec[0];
    }
    double dtOpen = now_sec() - t0;

    int cIters = (sz >= 1048576) ? 60 : (iters / 2);
    t0 = now_sec();
    for (int i = 0; i < cIters; i++) {
      ref_aead_seal_64(key, nonce, aad, 16u, pt, sz, ct, tag);
      acc ^= tag[0];
    }
    double dtRef = now_sec() - t0;

    double gbXor  = ((double)sz * (double)iters)  / (dtXor  * 1e9);
    double gbPoly = ((double)sz * (double)iters)  / (dtPoly * 1e9);
    double gbSeal = ((double)sz * (double)iters)  / (dtSeal * 1e9);
    double gbOpen = ((double)sz * (double)iters)  / (dtOpen * 1e9);
    double gbRef  = ((double)sz * (double)cIters) / (dtRef  * 1e9);
    printf("%-8s | %7.2f GB/s | %7.2f GB/s | %7.2f GB/s | %7.2f GB/s | %7.2f GB/s | %6.2fx\n",
           names[si], gbXor, gbPoly, gbSeal, gbOpen, gbRef, gbSeal / gbRef);
  }
  g_bench_sink = acc;
  free(pt); free(ct); free(dec);
  return 0;
}

static void print_usage(void) {
  printf("Usage: tant_aead_cli [--lib path] [--verify] [--bench] [--tamper-demo]\n");
  printf("       tant_aead_cli [--lib path] --seal --key <64hex> --nonce <24hex> [--aad <str>] --pt <str>\n");
  printf("       tant_aead_cli [--lib path] --open --key <64hex> --nonce <24hex> [--aad <str>] --ct <hex> --tag <32hex> [--hex]\n");
}

int main(int argc, char** argv) {
  const char* libPath = DEFAULT_LIB_PATH;
  int doVerify = 0, doBench = 0, doTamper = 0, doSeal = 0, doOpen = 0, outHex = 0;
  const char *hexKey = NULL, *hexNonce = NULL, *strAad = "", *strPt = NULL, *hexCt = NULL, *hexTag = NULL;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--lib") == 0) {
      if (i + 1 >= argc) { fprintf(stderr, "ERROR: --lib requires a path argument\n"); return 2; }
      libPath = argv[++i];
    } else if (strcmp(argv[i], "--verify") == 0) {
      doVerify = 1;
    } else if (strcmp(argv[i], "--bench") == 0) {
      doBench = 1;
    } else if (strcmp(argv[i], "--tamper-demo") == 0) {
      doTamper = 1;
    } else if (strcmp(argv[i], "--seal") == 0) {
      doSeal = 1;
    } else if (strcmp(argv[i], "--open") == 0) {
      doOpen = 1;
    } else if (strcmp(argv[i], "--hex") == 0) {
      outHex = 1;
    } else if (strcmp(argv[i], "--key") == 0) {
      if (i + 1 >= argc) { fprintf(stderr, "ERROR: --key requires 64 hex chars\n"); return 2; }
      hexKey = argv[++i];
    } else if (strcmp(argv[i], "--nonce") == 0) {
      if (i + 1 >= argc) { fprintf(stderr, "ERROR: --nonce requires 24 hex chars\n"); return 2; }
      hexNonce = argv[++i];
    } else if (strcmp(argv[i], "--aad") == 0) {
      if (i + 1 >= argc) { fprintf(stderr, "ERROR: --aad requires a string argument\n"); return 2; }
      strAad = argv[++i];
    } else if (strcmp(argv[i], "--pt") == 0) {
      if (i + 1 >= argc) { fprintf(stderr, "ERROR: --pt requires a string argument\n"); return 2; }
      strPt = argv[++i];
    } else if (strcmp(argv[i], "--ct") == 0) {
      if (i + 1 >= argc) { fprintf(stderr, "ERROR: --ct requires a hex string\n"); return 2; }
      hexCt = argv[++i];
    } else if (strcmp(argv[i], "--tag") == 0) {
      if (i + 1 >= argc) { fprintf(stderr, "ERROR: --tag requires 32 hex chars\n"); return 2; }
      hexTag = argv[++i];
    } else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
      print_usage();
      return 0;
    } else {
      fprintf(stderr, "ERROR: Unknown option '%s'\n", argv[i]);
      print_usage();
      return 2;
    }
  }
  if (!doVerify && !doBench && !doTamper && !doSeal && !doOpen) { doVerify = 1; doBench = 1; }

  TantCrypto tc;
  if (load_tant_crypto(&tc, libPath) != 0) return 2;

  int rc = 0;
  if (doVerify) rc |= run_verify_suite(&tc);
  if (doBench)  rc |= run_benchmark(&tc);

  if (doTamper) {
    uint8_t key[32], nonce[12], ct[128], tag[16], dec[128];
    for (size_t i = 0; i < 32; i++) key[i] = (uint8_t)(0x80u + i);
    for (size_t i = 0; i < 12; i++) nonce[i] = (uint8_t)(0x10u + i);
    const char* msg = "Tant Zero-Axiom Native RFC 8439 ChaCha20-Poly1305 AEAD payload!";
    size_t len = strlen(msg);
    tc.seal(key, nonce, (const uint8_t*)"hdr-v2", 6u, (const uint8_t*)msg, (uint64_t)len, ct, tag);
    printf("\n[Tamper Demo]\n  Plaintext : %s\n  Ciphertext: ", msg);
    print_hex(ct, len); printf("\n  Tag (16B) : "); print_hex(tag, 16); printf("\n");
    uint64_t rOk = tc.open(key, nonce, (const uint8_t*)"hdr-v2", 6u, ct, (uint64_t)len, tag, dec);
    printf("  Valid Open (rc=%llu): ", (unsigned long long)rOk);
    print_safe_ascii(dec, len); printf("\n");
    ct[len / 2] ^= 0x01u;
    memset(dec, 0xAA, len);
    uint64_t rBad = tc.open(key, nonce, (const uint8_t*)"hdr-v2", 6u, ct, (uint64_t)len, tag, dec);
    int allZero = 1; for (size_t i = 0; i < len; i++) if (dec[i] != 0) allZero = 0;
    printf("  After 1-bit flip -> Open rc=%llu (REJECTED!), pt_out zeroized=%s\n",
           (unsigned long long)rBad, allZero ? "YES (0 bytes leaked)" : "NO");
    if (rOk != TANT_OK || rBad != TANT_ERR_AUTH_FAILED || !allZero) rc |= 1;
  }

  if (doSeal) {
    if (!hexKey || !hexNonce || !strPt) {
      fprintf(stderr, "ERROR: --seal requires --key, --nonce, and --pt\n");
      lib_close(tc.lib); return 2;
    }
    uint8_t key[32], nonce[12], tag[16];
    size_t kLen = 0, nLen = 0;
    if (parse_hex(hexKey, key, 32, &kLen) != 0 || kLen != 32 ||
        parse_hex(hexNonce, nonce, 12, &nLen) != 0 || nLen != 12) {
      fprintf(stderr, "ERROR: Invalid --key (need 64 hex chars) or --nonce (need 24 hex chars)\n");
      lib_close(tc.lib); return 2;
    }
    size_t len = strlen(strPt);
    uint8_t* ct = (uint8_t*)malloc(len ? len : 1);
    if (!ct) { fprintf(stderr, "ERROR: Out of memory\n"); lib_close(tc.lib); return 2; }
    uint64_t r = tc.seal(key, nonce, (const uint8_t*)strAad, (uint64_t)strlen(strAad),
                         (const uint8_t*)strPt, (uint64_t)len, ct, tag);
    if (r != TANT_OK) {
      fprintf(stderr, "ERROR: tant_aead_seal failed (rc=%llu)\n", (unsigned long long)r);
      free(ct); lib_close(tc.lib); return 1;
    }
    printf("ct="); print_hex(ct, len); printf("\ntag="); print_hex(tag, 16); printf("\n");
    free(ct);
  }

  if (doOpen) {
    if (!hexKey || !hexNonce || !hexCt || !hexTag) {
      fprintf(stderr, "ERROR: --open requires --key, --nonce, --ct, and --tag\n");
      lib_close(tc.lib); return 2;
    }
    uint8_t key[32], nonce[12], tag[16];
    size_t kLen = 0, nLen = 0, tLen = 0, ctLen = 0;
    if (parse_hex(hexKey, key, 32, &kLen) != 0 || kLen != 32 ||
        parse_hex(hexNonce, nonce, 12, &nLen) != 0 || nLen != 12 ||
        parse_hex(hexTag, tag, 16, &tLen) != 0 || tLen != 16) {
      fprintf(stderr, "ERROR: Invalid hex inputs for --key/--nonce/--tag\n");
      lib_close(tc.lib); return 2;
    }
    size_t ctMax = strlen(hexCt) / 2 + 1;
    uint8_t* ct = (uint8_t*)malloc(ctMax);
    uint8_t* pt = (uint8_t*)malloc(ctMax + 1);
    if (!ct || !pt) {
      fprintf(stderr, "ERROR: Out of memory\n");
      free(ct); free(pt); lib_close(tc.lib); return 2;
    }
    if (parse_hex(hexCt, ct, ctMax, &ctLen) != 0) {
      fprintf(stderr, "ERROR: Invalid --ct hex\n");
      free(ct); free(pt); lib_close(tc.lib); return 2;
    }
    uint64_t r = tc.open(key, nonce, (const uint8_t*)strAad, (uint64_t)strlen(strAad),
                         ct, (uint64_t)ctLen, tag, pt);
    if (r != TANT_OK) {
      printf("AUTH_FAILED (rc=%llu, output buffer zeroized)\n", (unsigned long long)r);
      rc = 1;
    } else {
      printf("OK\n");
      if (outHex) { printf("pt_hex="); print_hex(pt, ctLen); printf("\n"); }
      else        { printf("pt="); print_safe_ascii(pt, ctLen); printf("\n"); }
    }
    free(ct); free(pt);
  }

  lib_close(tc.lib);
  return rc;
}
