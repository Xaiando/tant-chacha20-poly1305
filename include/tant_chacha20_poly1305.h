#ifndef TANT_CHACHA20_POLY1305_H
#define TANT_CHACHA20_POLY1305_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/*
 * Tant Milestone 093 (v0.3.0) — Audit-Hardened, OpenSSL-Beating RFC 8439 ChaCha20-Poly1305 Native C ABI
 * Emitted directly by tantc.exe (Lean 4.37.0) to standalone Win64 PE32+ .dll & Linux ELF64 .so.
 * Zero LLVM, zero MSVC/GCC, zero Python stdlib, zero Windows bcrypt.dll, zero OpenSSL.
 *
 * Security & ABI Contracts:
 *   1. Runtime CPU Dispatch: tant_cpu_features() probes CPUID + OSXSAVE + XGETBV(0) once and caches
 *      the result atomically in non-executable .data:
 *      - bit 0 (TANT_CPU_FEATURE_BMI2)       : BMI2 mulx Poly1305 (fallback: baseline mul r64)
 *      - bit 1 (TANT_CPU_FEATURE_AVX512F)    : AVX-512F ChaCha20 & short-message AEAD (fallback: scalar)
 *      - bit 2 (TANT_CPU_FEATURE_AVX512IFMA) : 8-lane AVX-512 IFMA Poly1305 (requires bits 0|1|2 == 7)
 *   2. Counter & Length Bounds:
 *      - tant_chacha20_xor rejects counter + ceil(len / 64) > 2^32 with TANT_ERR_COUNTER_OVERFLOW (2).
 *      - tant_aead_seal / tant_aead_open reject len > TANT_MAX_AEAD_BYTES (256 GiB - 64 B) with rc = 2.
 *   3. NULL-Pointer Rules:
 *      - Required fixed-size pointers (key32, nonce12, out64, tag16, expected_tag16) must be non-NULL.
 *      - Variable-length buffers (src, dst, msg, aad, pt, ct, pt_out) may be NULL ONLY when their
 *        corresponding length is 0; otherwise returns TANT_ERR_NULL_POINTER (3).
 *   4. Buffer Aliasing Rules:
 *      - Exact in-place operation is supported: src == dst (tant_chacha20_xor), pt == ct (tant_aead_seal),
 *        ct == pt_out (tant_aead_open), and pt_out == expected_tag16 (tant_aead_open).
 *      - ALL partial overlaps (including partial pt_out/expected_tag16) and ALL overlaps between output
 *        buffers (dst, ct, tag16, pt_out) and key32/nonce12/aad/pt are rejected fail-closed with
 *        TANT_ERR_OVERLAP (4) before writing output.
 *      - Note: on authentication failure (rc = 1), tant_aead_open zeroes pt_out[0..ct_len-1]; if called
 *        in-place with ct == pt_out, the ciphertext buffer is also zeroized on authentication failure.
 *   5. Secret Hygiene:
 *      - Stack key/OTK/Poly1305/IFMA scratch, volatile vector registers (zmm0..5, zmm16..31), and
 *        scratch GPRs (rcx, rdx, r8..r11) are explicitly scrubbed before returning.
 */

#define TANT_KEY_BYTES      32u
#define TANT_NONCE_BYTES    12u
#define TANT_TAG_BYTES      16u
#define TANT_BLOCK_BYTES    64u
#define TANT_MAX_AEAD_BYTES 274877906880ULL /* (2^32 - 1) * 64 B = 0x3FFFFFFFC0ULL (~256 GiB) */

/* Bit flags returned by tant_cpu_features() */
#define TANT_CPU_FEATURE_BMI2       (1ULL << 0) /* CPUID.7.0:EBX[8]  (BMI2 mulx) */
#define TANT_CPU_FEATURE_AVX512F    (1ULL << 1) /* CPUID.7.0:EBX[16] + OSXSAVE + XCR0[7:5,2:1]==0xE6 */
#define TANT_CPU_FEATURE_AVX512IFMA (1ULL << 2) /* CPUID.7.0:EBX[21] + AVX512F + OSXSAVE + XCR0 */

typedef enum TantCryptoStatus {
    TANT_OK                   = 0, /* Operation succeeded */
    TANT_ERR_AUTH_FAILED      = 1, /* Tag verification failed (pt_out zeroized) */
    TANT_ERR_COUNTER_OVERFLOW = 2, /* 32-bit ChaCha20 block counter overflow / > 256 GiB */
    TANT_ERR_NULL_POINTER     = 3, /* Required pointer argument was NULL */
    TANT_ERR_OVERLAP          = 4  /* Disallowed partial or metadata buffer overlap */
} TantCryptoStatus;

/* Function-pointer typedefs for dynamic loading (LoadLibraryA / dlopen) */
typedef uint64_t (*tant_cpu_features_fn)(void);

typedef uint64_t (*tant_chacha20_block_fn)(
    const uint8_t* key32,
    uint32_t       counter,
    const uint8_t* nonce12,
    uint8_t*       out64);

typedef uint64_t (*tant_chacha20_xor_fn)(
    const uint8_t* key32,
    uint32_t       counter,
    const uint8_t* nonce12,
    const uint8_t* src,
    uint8_t*       dst,
    uint64_t       len);

typedef uint64_t (*tant_poly1305_mac_fn)(
    const uint8_t* key32,
    const uint8_t* msg,
    uint64_t       len,
    uint8_t*       tag16);

typedef uint64_t (*tant_aead_seal_fn)(
    const uint8_t* key32,
    const uint8_t* nonce12,
    const uint8_t* aad,
    uint64_t       aad_len,
    const uint8_t* pt,
    uint64_t       pt_len,
    uint8_t*       ct,
    uint8_t*       tag16);

typedef uint64_t (*tant_aead_open_fn)(
    const uint8_t* key32,
    const uint8_t* nonce12,
    const uint8_t* aad,
    uint64_t       aad_len,
    const uint8_t* ct,
    uint64_t       ct_len,
    const uint8_t* expected_tag16,
    uint8_t*       pt_out);

/* Direct linkable prototypes (define TANT_NO_PROTOTYPES if loading dynamically only) */
#ifndef TANT_NO_PROTOTYPES
#ifndef TANT_API
#  define TANT_API extern
#endif

TANT_API uint64_t tant_cpu_features(void);

TANT_API uint64_t tant_chacha20_block(
    const uint8_t* key32,
    uint32_t       counter,
    const uint8_t* nonce12,
    uint8_t*       out64);

TANT_API uint64_t tant_chacha20_xor(
    const uint8_t* key32,
    uint32_t       counter,
    const uint8_t* nonce12,
    const uint8_t* src,
    uint8_t*       dst,
    uint64_t       len);

TANT_API uint64_t tant_poly1305_mac(
    const uint8_t* key32,
    const uint8_t* msg,
    uint64_t       len,
    uint8_t*       tag16);

TANT_API uint64_t tant_aead_seal(
    const uint8_t* key32,
    const uint8_t* nonce12,
    const uint8_t* aad,
    uint64_t       aad_len,
    const uint8_t* pt,
    uint64_t       pt_len,
    uint8_t*       ct,
    uint8_t*       tag16);

TANT_API uint64_t tant_aead_open(
    const uint8_t* key32,
    const uint8_t* nonce12,
    const uint8_t* aad,
    uint64_t       aad_len,
    const uint8_t* ct,
    uint64_t       ct_len,
    const uint8_t* expected_tag16,
    uint8_t*       pt_out);
#endif /* TANT_NO_PROTOTYPES */

#ifdef __cplusplus
}
#endif

#endif /* TANT_CHACHA20_POLY1305_H */
