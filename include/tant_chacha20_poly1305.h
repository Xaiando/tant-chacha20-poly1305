#ifndef TANT_CHACHA20_POLY1305_H
#define TANT_CHACHA20_POLY1305_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/*
 * Tant Milestone 091 — Zero-Axiom Verified RFC 8439 ChaCha20-Poly1305 AEAD Native C ABI
 * Emitted directly by tantc.exe (Lean 4.37.0) to standalone Win64 PE32+ .dll & Linux ELF64 .so
 * Zero LLVM, zero MSVC/GCC, zero Python stdlib, zero Windows bcrypt.dll, zero OpenSSL.
 */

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

/* Returns 0 on valid tag + decrypted pt_out; returns 1 on auth failure and zeroes pt_out[0..ct_len-1]. */
typedef uint64_t (*tant_aead_open_fn)(
    const uint8_t* key32,
    const uint8_t* nonce12,
    const uint8_t* aad,
    uint64_t       aad_len,
    const uint8_t* ct,
    uint64_t       ct_len,
    const uint8_t* expected_tag16,
    uint8_t*       pt_out);

#ifdef __cplusplus
}
#endif

#endif /* TANT_CHACHA20_POLY1305_H */
