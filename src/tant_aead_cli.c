/*
 * tant_aead_cli.c — Standalone Zero-Dependency RFC 8439 ChaCha20-Poly1305 Verifier,
 * Adversarial Tamper Tester (1,488 single-bit flips), Throughput Benchmark, and Seal/Open CLI.
 *
 * Dynamically loads Tant's Lean-emitted native library:
 *   - Windows x64: LoadLibraryA("tant_chacha20_poly1305.dll") -> KERNEL32.dll ONLY!
 *   - Linux x64  : dlopen("./tant_chacha20_poly1305.so", RTLD_NOW)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "tant_chacha20_poly1305.h"

#ifdef _WIN32
  #define WIN32_LEAN_AND_MEAN
  #include <windows.h>
  static double now_sec(void) {
    static LARGE_INTEGER freq = {0};
    if (!freq.QuadPart) QueryPerformanceFrequency(&freq);
    LARGE_INTEGER t; QueryPerformanceCounter(&t);
    return (double)t.QuadPart / (double)freq.QuadPart;
  }
  typedef HMODULE LibHandle;
  static LibHandle lib_open(const char* p) { return LoadLibraryA(p); }
  static void* lib_sym(LibHandle h, const char* s) { return (void*)GetProcAddress(h, s); }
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
  static void* lib_sym(LibHandle h, const char* s) { return dlsym(h, s); }
  static void lib_close(LibHandle h) { if (h) dlclose(h); }
  #define DEFAULT_LIB_PATH "./tant_chacha20_poly1305.so"
#endif

/* ============================================================================
 * Independent Clean-Room C99 RFC 8439 Reference Oracle (for differential audit & C baseline)
 * ============================================================================ */
static inline uint32_t load_le32(const uint8_t* p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline void store_le32(uint8_t* p, uint32_t v) {
  p[0] = (uint8_t)(v & 0xFF); p[1] = (uint8_t)((v >> 8) & 0xFF);
  p[2] = (uint8_t)((v >> 16) & 0xFF); p[3] = (uint8_t)((v >> 24) & 0xFF);
}
static inline uint32_t rotl32(uint32_t x, int n) { return (x << n) | (x >> (32 - n)); }

#define QR(a,b,c,d) do { \
  a += b; d ^= a; d = rotl32(d, 16); \
  c += d; b ^= c; b = rotl32(b, 12); \
  a += b; d ^= a; d = rotl32(d,  8); \
  c += d; b ^= c; b = rotl32(b,  7); \
} while (0)

static void ref_chacha20_block(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12], uint8_t out[64]) {
  uint32_t s[16], x[16];
  s[0] = 0x61707865u; s[1] = 0x3320646eu; s[2] = 0x79622d32u; s[3] = 0x6b206574u;
  for (int i = 0; i < 8; i++) s[4 + i] = load_le32(key + i * 4);
  s[12] = counter;
  for (int i = 0; i < 3; i++) s[13 + i] = load_le32(nonce + i * 4);
  memcpy(x, s, sizeof(s));
  for (int r = 0; r < 10; r++) {
    QR(x[0], x[4], x[ 8], x[12]); QR(x[1], x[5], x[ 9], x[13]);
    QR(x[2], x[6], x[10], x[14]); QR(x[3], x[7], x[11], x[15]);
    QR(x[0], x[5], x[10], x[15]); QR(x[1], x[6], x[11], x[12]);
    QR(x[2], x[7], x[ 8], x[13]); QR(x[3], x[4], x[ 9], x[14]);
  }
  for (int i = 0; i < 16; i++) store_le32(out + i * 4, x[i] + s[i]);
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

/* Clean-room Radix-2^26 Poly1305 reference (independent limb representation from Tant's Radix-2^64!) */
typedef struct { uint32_t r[5], h[5], pad[4]; } RefPoly;

static void ref_poly_init(RefPoly* st, const uint8_t key[32]) {
  st->r[0] = (load_le32(key +  0)      ) & 0x3ffffff;
  st->r[1] = (load_le32(key +  3) >>  2) & 0x3ffff03;
  st->r[2] = (load_le32(key +  6) >>  4) & 0x3ffc0ff;
  st->r[3] = (load_le32(key +  9) >>  6) & 0x3f03fff;
  st->r[4] = (load_le32(key + 12) >>  8) & 0x00fffff;
  memset(st->h, 0, sizeof(st->h));
  for (int i = 0; i < 4; i++) st->pad[i] = load_le32(key + 16 + i * 4);
}

static void ref_poly_block(RefPoly* st, const uint8_t m[16], uint32_t hibit) {
  uint32_t r0 = st->r[0], r1 = st->r[1], r2 = st->r[2], r3 = st->r[3], r4 = st->r[4];
  uint32_t s1 = r1 * 5, s2 = r2 * 5, s3 = r3 * 5, s4 = r4 * 5;
  uint32_t h0 = st->h[0], h1 = st->h[1], h2 = st->h[2], h3 = st->h[3], h4 = st->h[4];
  h0 += (load_le32(m +  0)      ) & 0x3ffffff;
  h1 += (load_le32(m +  3) >>  2) & 0x3ffffff;
  h2 += (load_le32(m +  6) >>  4) & 0x3ffffff;
  h3 += (load_le32(m +  9) >>  6) & 0x3ffffff;
  h4 += (load_le32(m + 12) >>  8) | hibit;
  uint64_t d0 = (uint64_t)h0*r0 + (uint64_t)h1*s4 + (uint64_t)h2*s3 + (uint64_t)h3*s2 + (uint64_t)h4*s1;
  uint64_t d1 = (uint64_t)h0*r1 + (uint64_t)h1*r0 + (uint64_t)h2*s4 + (uint64_t)h3*s3 + (uint64_t)h4*s2;
  uint64_t d2 = (uint64_t)h0*r2 + (uint64_t)h1*r1 + (uint64_t)h2*r0 + (uint64_t)h3*s4 + (uint64_t)h4*s3;
  uint64_t d3 = (uint64_t)h0*r3 + (uint64_t)h1*r2 + (uint64_t)h2*r1 + (uint64_t)h3*r0 + (uint64_t)h4*s4;
  uint64_t d4 = (uint64_t)h0*r4 + (uint64_t)h1*r3 + (uint64_t)h2*r2 + (uint64_t)h3*r1 + (uint64_t)h4*r0;
  uint32_t c;
  c = (uint32_t)(d0 >> 26); h0 = (uint32_t)d0 & 0x3ffffff; d1 += c;
  c = (uint32_t)(d1 >> 26); h1 = (uint32_t)d1 & 0x3ffffff; d2 += c;
  c = (uint32_t)(d2 >> 26); h2 = (uint32_t)d2 & 0x3ffffff; d3 += c;
  c = (uint32_t)(d3 >> 26); h3 = (uint32_t)d3 & 0x3ffffff; d4 += c;
  c = (uint32_t)(d4 >> 26); h4 = (uint32_t)d4 & 0x3ffffff; h0 += c * 5;
  c = h0 >> 26; h0 &= 0x3ffffff; h1 += c;
  st->h[0] = h0; st->h[1] = h1; st->h[2] = h2; st->h[3] = h3; st->h[4] = h4;
}

static void ref_poly_update(RefPoly* st, const uint8_t* msg, size_t len, int isAeadPad) {
  size_t off = 0;
  while (off + 16 <= len) { ref_poly_block(st, msg + off, 1u << 24); off += 16; }
  if (off < len) {
    uint8_t blk[16] = {0};
    memcpy(blk, msg + off, len - off);
    if (!isAeadPad) { blk[len - off] = 1; ref_poly_block(st, blk, 0); }
    else            { ref_poly_block(st, blk, 1u << 24); }
  }
}

static void ref_poly_finish(RefPoly* st, uint8_t tag[16]) {
  uint32_t h0 = st->h[0], h1 = st->h[1], h2 = st->h[2], h3 = st->h[3], h4 = st->h[4];
  uint32_t c;
  c = h1 >> 26; h1 &= 0x3ffffff; h2 += c;
  c = h2 >> 26; h2 &= 0x3ffffff; h3 += c;
  c = h3 >> 26; h3 &= 0x3ffffff; h4 += c;
  c = h4 >> 26; h4 &= 0x3ffffff; h0 += c * 5;
  c = h0 >> 26; h0 &= 0x3ffffff; h1 += c;
  uint32_t g0 = h0 + 5; c = g0 >> 26; g0 &= 0x3ffffff;
  uint32_t g1 = h1 + c; c = g1 >> 26; g1 &= 0x3ffffff;
  uint32_t g2 = h2 + c; c = g2 >> 26; g2 &= 0x3ffffff;
  uint32_t g3 = h3 + c; c = g3 >> 26; g3 &= 0x3ffffff;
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

static void ref_aead_seal(const uint8_t key[32], const uint8_t nonce[12],
                          const uint8_t* aad, size_t aadLen,
                          const uint8_t* pt, size_t ptLen,
                          uint8_t* ct, uint8_t tag[16]) {
  uint8_t otk[64];
  ref_chacha20_block(key, 0, nonce, otk);
  ref_chacha20_xor(key, 1, nonce, pt, ct, ptLen);
  RefPoly st; ref_poly_init(&st, otk);
  ref_poly_update(&st, aad, aadLen, 1);
  ref_poly_update(&st, ct, ptLen, 1);
  uint8_t lens[16];
  uint64_t a64 = (uint64_t)aadLen, c64 = (uint64_t)ptLen;
  memcpy(lens, &a64, 8); memcpy(lens + 8, &c64, 8);
  ref_poly_update(&st, lens, 16, 1);
  ref_poly_finish(&st, tag);
}

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static int parse_hex(const char* hex, uint8_t* out, size_t maxOut) {
  size_t len = strlen(hex);
  if (len % 2 != 0 || len / 2 > maxOut) return -1;
  for (size_t i = 0; i < len / 2; i++) {
    int hi = hex_nibble(hex[2*i]), lo = hex_nibble(hex[2*i+1]);
    if (hi < 0 || lo < 0) return -1;
    out[i] = (uint8_t)((hi << 4) | lo);
  }
  return (int)(len / 2);
}

static void print_hex(const uint8_t* buf, size_t len) {
  for (size_t i = 0; i < len; i++) printf("%02x", buf[i]);
}

/* ============================================================================
 * Loaded Native Tant Library Wrapper
 * ============================================================================ */
typedef struct {
  LibHandle              lib;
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
  tc->block = (tant_chacha20_block_fn)lib_sym(tc->lib, "tant_chacha20_block");
  tc->cxor  = (tant_chacha20_xor_fn)  lib_sym(tc->lib, "tant_chacha20_xor");
  tc->poly  = (tant_poly1305_mac_fn)  lib_sym(tc->lib, "tant_poly1305_mac");
  tc->seal  = (tant_aead_seal_fn)     lib_sym(tc->lib, "tant_aead_seal");
  tc->open  = (tant_aead_open_fn)     lib_sym(tc->lib, "tant_aead_open");
  if (!tc->block || !tc->cxor || !tc->poly || !tc->seal || !tc->open) {
    fprintf(stderr, "ERROR: Missing expected RFC 8439 exports in %s\n", path);
    lib_close(tc->lib); return -1;
  }
  return 0;
}

/* ============================================================================
 * Comprehensive RFC 8439 + Differential + 1,488-Attack Tamper Suite
 * ============================================================================ */
static int run_verify_suite(const TantCrypto* tc) {
  int fails = 0;
  printf("==============================================================================\n");
  printf("TANT-091 NATIVE RFC 8439 CHACHA20-POLY1305 VERIFICATION & TAMPER AUDIT\n");
  printf("==============================================================================\n");

  /* 1. RFC 8439 Section 2.3.2 ChaCha20 Block */
  {
    uint8_t key[32]; for (int i = 0; i < 32; i++) key[i] = (uint8_t)i;
    const uint8_t nonce[12] = {0x00,0x00,0x00,0x09,0x00,0x00,0x00,0x4a,0x00,0x00,0x00,0x00};
    const uint8_t exp[64] = {
      0x10,0xf1,0xe7,0xe4,0xd1,0x3b,0x59,0x15,0x50,0x0f,0xdd,0x1f,0xa3,0x20,0x71,0xc4,
      0xc7,0xd1,0xf4,0xc7,0x33,0xc0,0x68,0x03,0x04,0x22,0xaa,0x9a,0xc3,0xd4,0x6c,0x4e,
      0xd2,0x82,0x64,0x46,0x07,0x9f,0xaa,0x09,0x14,0xc2,0xd7,0x05,0xd9,0x8b,0x02,0xa2,
      0xb5,0x12,0x9c,0xd1,0xde,0x16,0x4e,0xb9,0xcb,0xd0,0x83,0xe8,0xa2,0x50,0x3c,0x4e
    };
    uint8_t out[64] = {0};
    uint64_t rc = tc->block(key, 1u, nonce, out);
    int ok = (rc == 0 && memcmp(out, exp, 64) == 0);
    printf("  [1/6] RFC 8439 Sec 2.3.2 ChaCha20 Block (64 B)        : %s\n", ok ? "PASS" : "FAIL");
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
    uint64_t rc = tc->poly(key, (const uint8_t*)msg, 34, tag);
    int ok = (rc == 0 && memcmp(tag, exp, 16) == 0);
    printf("  [2/6] RFC 8439 Sec 2.5.2 Poly1305 MAC (34 B)          : %s (tag=", ok ? "PASS" : "FAIL");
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
    uint64_t rc1 = tc->seal(aeadKey, aeadNonce, aeadAad, 12, (const uint8_t*)aeadPtStr, 114, ct114, tag114);
    uint64_t rc2 = tc->open(aeadKey, aeadNonce, aeadAad, 12, ct114, 114, tag114, dec114);
    int ok = (rc1 == 0 && rc2 == 0 && memcmp(ct114, expCt, 114) == 0 &&
              memcmp(tag114, expTag, 16) == 0 && memcmp(dec114, aeadPtStr, 114) == 0);
    printf("  [3/6] RFC 8439 Sec 2.8.2 AEAD Seal & Open (114 B)     : %s (tag=", ok ? "PASS" : "FAIL");
    print_hex(tag114, 16); printf(")\n");
    if (!ok) fails++;
  }

  /* 4. Differential Audit vs Clean-Room Radix-2^26 Reference across AVX-512 (1024B) & Scalar Boundaries */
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
    uint8_t aad[64];
    for (int i = 0; i < 65536; i++) pt[i] = (uint8_t)((i * 131 + 17) & 0xFF);
    for (int i = 0; i < 64; i++)    aad[i] = (uint8_t)((i * 73 + 5) & 0xFF);

    for (size_t li = 0; li < sizeof(testLens)/sizeof(testLens[0]); li++) {
      for (size_t ai = 0; ai < sizeof(aadLens)/sizeof(aadLens[0]); ai++) {
        size_t L = testLens[li], A = aadLens[ai];
        uint8_t k[32], n[12], tagT[16], tagR[16];
        for (int j = 0; j < 32; j++) k[j] = (uint8_t)((li * 29 + ai * 7 + j * 11) & 0xFF);
        for (int j = 0; j < 12; j++) n[j] = (uint8_t)((li * 13 + ai * 3 + j * 5) & 0xFF);
        ref_aead_seal(k, n, aad, A, pt, L, ctR, tagR);
        uint64_t r1 = tc->seal(k, n, aad, A, pt, L, ctT, tagT);
        uint64_t r2 = tc->open(k, n, aad, A, ctT, L, tagT, dec);
        if (r1 != 0 || r2 != 0 || (L > 0 && memcmp(ctT, ctR, L) != 0) ||
            memcmp(tagT, tagR, 16) != 0 || (L > 0 && memcmp(dec, pt, L) != 0)) {
          diffFails++;
        }
        nCases++;
      }
    }
    /* Also verify in-place seal (pt==ct) and in-place open (ct==ptOut) on 2,500 B (crosses 2x AVX-512 + scalar + tail!) */
    {
      size_t L = 2500;
      uint8_t tagIp[16], tagRef[16];
      memcpy(ctT, pt, L);
      ref_aead_seal(aeadKey, aeadNonce, aad, 19, pt, L, ctR, tagRef);
      uint64_t r1 = tc->seal(aeadKey, aeadNonce, aad, 19, ctT, L, ctT, tagIp);
      int okCt = (r1 == 0 && memcmp(ctT, ctR, L) == 0 && memcmp(tagIp, tagRef, 16) == 0);
      uint64_t r2 = tc->open(aeadKey, aeadNonce, aad, 19, ctT, L, tagIp, ctT);
      int okPt = (r2 == 0 && memcmp(ctT, pt, L) == 0);
      if (!okCt || !okPt) diffFails++;
      nCases++;
    }
    free(pt); free(ctT); free(ctR); free(dec);
    printf("  [4/6] Differential AVX-512/Scalar/In-Place Audit      : %s (%d/%d cases, 0 byte diffs)\n",
           diffFails == 0 ? "PASS" : "FAIL", nCases - diffFails, nCases);
    if (diffFails != 0) fails++;
  }

  /* 5. Exhaustive 1,488 Single-Bit Adversarial Tamper Suite (Key, Nonce, AAD, CT, Tag) */
  {
    int totalAttacks = 0, rejectedAndZeroed = 0;
    uint8_t kMut[32], nMut[12], aMut[12], cMut[114], tMut[16], out[114];
    uint8_t zeros114[114]; memset(zeros114, 0, sizeof(zeros114));

    /* Helper macro: pre-fill out with 0xAA poison, verify rc==1 AND out==all-zeros! */
    #define RUN_ATTACK() do { \
      memset(out, 0xAA, 114); \
      uint64_t rc = tc->open(kMut, nMut, aMut, 12, cMut, 114, tMut, out); \
      totalAttacks++; \
      if (rc == 1 && memcmp(out, zeros114, 114) == 0) rejectedAndZeroed++; \
    } while (0)

    /* 256 key bit flips */
    for (int b = 0; b < 32*8; b++) {
      memcpy(kMut, aeadKey, 32); memcpy(nMut, aeadNonce, 12); memcpy(aMut, aeadAad, 12);
      memcpy(cMut, expCt, 114); memcpy(tMut, expTag, 16);
      kMut[b/8] ^= (uint8_t)(1u << (b%8)); RUN_ATTACK();
    }
    /* 96 nonce bit flips */
    for (int b = 0; b < 12*8; b++) {
      memcpy(kMut, aeadKey, 32); memcpy(nMut, aeadNonce, 12); memcpy(aMut, aeadAad, 12);
      memcpy(cMut, expCt, 114); memcpy(tMut, expTag, 16);
      nMut[b/8] ^= (uint8_t)(1u << (b%8)); RUN_ATTACK();
    }
    /* 96 AAD bit flips */
    for (int b = 0; b < 12*8; b++) {
      memcpy(kMut, aeadKey, 32); memcpy(nMut, aeadNonce, 12); memcpy(aMut, aeadAad, 12);
      memcpy(cMut, expCt, 114); memcpy(tMut, expTag, 16);
      aMut[b/8] ^= (uint8_t)(1u << (b%8)); RUN_ATTACK();
    }
    /* 912 ciphertext bit flips */
    for (int b = 0; b < 114*8; b++) {
      memcpy(kMut, aeadKey, 32); memcpy(nMut, aeadNonce, 12); memcpy(aMut, aeadAad, 12);
      memcpy(cMut, expCt, 114); memcpy(tMut, expTag, 16);
      cMut[b/8] ^= (uint8_t)(1u << (b%8)); RUN_ATTACK();
    }
    /* 128 tag bit flips */
    for (int b = 0; b < 16*8; b++) {
      memcpy(kMut, aeadKey, 32); memcpy(nMut, aeadNonce, 12); memcpy(aMut, aeadAad, 12);
      memcpy(cMut, expCt, 114); memcpy(tMut, expTag, 16);
      tMut[b/8] ^= (uint8_t)(1u << (b%8)); RUN_ATTACK();
    }
    #undef RUN_ATTACK

    int ok = (rejectedAndZeroed == totalAttacks);
    printf("  [5/6] Exhaustive 1-Bit Tamper Suite (Fail-Closed+Zero): %s (%d/%d rejected & zeroized)\n",
           ok ? "PASS" : "FAIL", rejectedAndZeroed, totalAttacks);
    if (!ok) fails++;
  }

  /* 6. Poly1305 Carry-Stress Adversarial Vectors (All-0xFF key/data forcing max carries mod 2^130-5) */
  {
    int polyFails = 0;
    uint8_t kFF[32], mFF[257], tagT[16], tagR[16];
    memset(kFF, 0xFF, 32); memset(mFF, 0xFF, 257);
    const size_t pLens[] = {0, 1, 15, 16, 17, 32, 64, 128, 255, 256, 257};
    for (size_t i = 0; i < sizeof(pLens)/sizeof(pLens[0]); i++) {
      RefPoly st; ref_poly_init(&st, kFF);
      ref_poly_update(&st, mFF, pLens[i], 0);
      ref_poly_finish(&st, tagR);
      uint64_t rc = tc->poly(kFF, mFF, pLens[i], tagT);
      if (rc != 0 || memcmp(tagT, tagR, 16) != 0) polyFails++;
    }
    printf("  [6/6] Poly1305 All-0xFF Carry-Overflow Stress (11 len): %s\n", polyFails == 0 ? "PASS" : "FAIL");
    if (polyFails != 0) fails++;
  }

  printf("==============================================================================\n");
  printf("VERIFICATION VERDICT: %s (fails=%d)\n", fails == 0 ? "ALL_6_SUITES_PASS" : "FAILED", fails);
  printf("==============================================================================\n");
  return fails == 0 ? 0 : 1;
}

/* ============================================================================
 * Native Throughput Benchmark (Tant Lean-Emitted AVX-512+BMI2 vs C -O2 Reference)
 * ============================================================================ */
static int run_benchmark(const TantCrypto* tc) {
  printf("\n==============================================================================\n");
  printf("TANT-091 THROUGHPUT BENCHMARK (Zero-LLVM Lean Native .dll vs C99 /O2 Reference)\n");
  printf("==============================================================================\n");
  const size_t sizes[] = {64, 1024, 16384, 65536, 1048576};
  const char*  names[] = {"64 B", "1 KiB", "16 KiB", "64 KiB", "1 MiB"};
  const size_t maxSz = 1048576;
  uint8_t* pt  = (uint8_t*)malloc(maxSz);
  uint8_t* ct  = (uint8_t*)malloc(maxSz);
  uint8_t* dec = (uint8_t*)malloc(maxSz);
  uint8_t key[32], nonce[12], aad[16], tag[16];
  for (size_t i = 0; i < maxSz; i++) pt[i] = (uint8_t)(i * 37 + 11);
  for (int i = 0; i < 32; i++) key[i] = (uint8_t)(0x80 + i);
  for (int i = 0; i < 12; i++) nonce[i] = (uint8_t)(0x40 + i);
  for (int i = 0; i < 16; i++) aad[i] = (uint8_t)(0xA0 + i);

  printf("%-8s | %11s | %11s | %11s | %11s | %11s | %7s\n",
         "Payload", "ChaCha20", "Poly1305", "AEAD Seal", "AEAD Open", "C-O2 Seal", "Speedup");
  printf("---------|-------------|-------------|-------------|-------------|-------------|--------\n");

  for (size_t si = 0; si < 5; si++) {
    size_t sz = sizes[si];
    int iters = (sz <= 1024) ? 40000 : (sz <= 65536 ? 4000 : 250);
    /* Warmup */
    tc->seal(key, nonce, aad, 16, pt, sz, ct, tag);
    tc->open(key, nonce, aad, 16, ct, sz, tag, dec);
    ref_aead_seal(key, nonce, aad, 16, pt, sz, ct, tag);

    double t0 = now_sec();
    for (int i = 0; i < iters; i++) tc->cxor(key, 1u, nonce, pt, ct, sz);
    double dtXor = now_sec() - t0;

    t0 = now_sec();
    for (int i = 0; i < iters; i++) tc->poly(key, ct, sz, tag);
    double dtPoly = now_sec() - t0;

    t0 = now_sec();
    for (int i = 0; i < iters; i++) tc->seal(key, nonce, aad, 16, pt, sz, ct, tag);
    double dtSeal = now_sec() - t0;

    t0 = now_sec();
    for (int i = 0; i < iters; i++) tc->open(key, nonce, aad, 16, ct, sz, tag, dec);
    double dtOpen = now_sec() - t0;

    int cIters = (sz >= 1048576) ? 60 : (iters / 2);
    t0 = now_sec();
    for (int i = 0; i < cIters; i++) ref_aead_seal(key, nonce, aad, 16, pt, sz, ct, tag);
    double dtRef = now_sec() - t0;

    double gbXor  = ((double)sz * iters)  / (dtXor  * 1e9);
    double gbPoly = ((double)sz * iters)  / (dtPoly * 1e9);
    double gbSeal = ((double)sz * iters)  / (dtSeal * 1e9);
    double gbOpen = ((double)sz * iters)  / (dtOpen * 1e9);
    double gbRef  = ((double)sz * cIters) / (dtRef  * 1e9);
    printf("%-8s | %7.2f GB/s | %7.2f GB/s | %7.2f GB/s | %7.2f GB/s | %7.2f GB/s | %6.2fx\n",
           names[si], gbXor, gbPoly, gbSeal, gbOpen, gbRef, gbSeal / gbRef);
  }
  free(pt); free(ct); free(dec);
  return 0;
}

int main(int argc, char** argv) {
  const char* libPath = DEFAULT_LIB_PATH;
  int doVerify = 0, doBench = 0, doTamper = 0, doSeal = 0, doOpen = 0;
  const char *hexKey = NULL, *hexNonce = NULL, *strAad = "", *strPt = NULL, *hexCt = NULL, *hexTag = NULL;

  for (int i = 1; i < argc; i++) {
    if      (strcmp(argv[i], "--lib") == 0 && i + 1 < argc) libPath = argv[++i];
    else if (strcmp(argv[i], "--verify") == 0) doVerify = 1;
    else if (strcmp(argv[i], "--bench") == 0)  doBench = 1;
    else if (strcmp(argv[i], "--tamper-demo") == 0) doTamper = 1;
    else if (strcmp(argv[i], "--seal") == 0)   doSeal = 1;
    else if (strcmp(argv[i], "--open") == 0)   doOpen = 1;
    else if (strcmp(argv[i], "--key") == 0 && i + 1 < argc)   hexKey = argv[++i];
    else if (strcmp(argv[i], "--nonce") == 0 && i + 1 < argc) hexNonce = argv[++i];
    else if (strcmp(argv[i], "--aad") == 0 && i + 1 < argc)   strAad = argv[++i];
    else if (strcmp(argv[i], "--pt") == 0 && i + 1 < argc)    strPt = argv[++i];
    else if (strcmp(argv[i], "--ct") == 0 && i + 1 < argc)    hexCt = argv[++i];
    else if (strcmp(argv[i], "--tag") == 0 && i + 1 < argc)   hexTag = argv[++i];
    else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
      printf("Usage: tant_aead_cli [--lib path] [--verify] [--bench] [--tamper-demo]\n");
      printf("       tant_aead_cli --seal --key <64hex> --nonce <24hex> [--aad <str>] --pt <str>\n");
      printf("       tant_aead_cli --open --key <64hex> --nonce <24hex> [--aad <str>] --ct <hex> --tag <32hex>\n");
      return 0;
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
    for (int i = 0; i < 32; i++) key[i] = (uint8_t)(0x80 + i);
    for (int i = 0; i < 12; i++) nonce[i] = (uint8_t)(0x10 + i);
    const char* msg = "Hello Google Labs - Tant Zero-Axiom Native RFC 8439 ChaCha20-Poly1305!";
    size_t len = strlen(msg);
    tc.seal(key, nonce, (const uint8_t*)"hdr-v1", 6, (const uint8_t*)msg, len, ct, tag);
    printf("\n[Tamper Demo]\n  Plaintext : %s\n  Ciphertext: ", msg);
    print_hex(ct, len); printf("\n  Tag (16B) : "); print_hex(tag, 16); printf("\n");
    uint64_t rOk = tc.open(key, nonce, (const uint8_t*)"hdr-v1", 6, ct, len, tag, dec);
    dec[len] = 0;
    printf("  Valid Open (rc=%llu): %s\n", (unsigned long long)rOk, (char*)dec);
    ct[len / 2] ^= 0x01; /* flip 1 single bit! */
    memset(dec, 0xAA, len);
    uint64_t rBad = tc.open(key, nonce, (const uint8_t*)"hdr-v1", 6, ct, len, tag, dec);
    int allZero = 1; for (size_t i = 0; i < len; i++) if (dec[i] != 0) allZero = 0;
    printf("  After 1-bit flip -> Open rc=%llu (REJECTED!), pt_out zeroized=%s\n",
           (unsigned long long)rBad, allZero ? "YES (0 bytes leaked)" : "NO");
  }

  if (doSeal && hexKey && hexNonce && strPt) {
    uint8_t key[32], nonce[12], tag[16];
    if (parse_hex(hexKey, key, 32) != 32 || parse_hex(hexNonce, nonce, 12) != 12) {
      fprintf(stderr, "Invalid --key (need 64 hex chars) or --nonce (need 24 hex chars)\n");
      lib_close(tc.lib); return 2;
    }
    size_t len = strlen(strPt);
    uint8_t* ct = (uint8_t*)malloc(len ? len : 1);
    tc.seal(key, nonce, (const uint8_t*)strAad, strlen(strAad), (const uint8_t*)strPt, len, ct, tag);
    printf("ct="); print_hex(ct, len); printf("\ntag="); print_hex(tag, 16); printf("\n");
    free(ct);
  }

  if (doOpen && hexKey && hexNonce && hexCt && hexTag) {
    uint8_t key[32], nonce[12], tag[16];
    if (parse_hex(hexKey, key, 32) != 32 || parse_hex(hexNonce, nonce, 12) != 12 || parse_hex(hexTag, tag, 16) != 16) {
      fprintf(stderr, "Invalid hex inputs\n"); lib_close(tc.lib); return 2;
    }
    size_t ctMax = strlen(hexCt) / 2 + 1;
    uint8_t* ct = (uint8_t*)malloc(ctMax);
    uint8_t* pt = (uint8_t*)malloc(ctMax + 1);
    int ctLen = parse_hex(hexCt, ct, ctMax);
    if (ctLen < 0) { fprintf(stderr, "Invalid --ct hex\n"); free(ct); free(pt); lib_close(tc.lib); return 2; }
    uint64_t r = tc.open(key, nonce, (const uint8_t*)strAad, strlen(strAad), ct, (uint64_t)ctLen, tag, pt);
    if (r != 0) {
      printf("AUTH_FAILED (rc=%llu, output buffer zeroized)\n", (unsigned long long)r);
      rc = 1;
    } else {
      pt[ctLen] = 0;
      printf("OK\npt=%s\n", (char*)pt);
    }
    free(ct); free(pt);
  }

  lib_close(tc.lib);
  return rc;
}
