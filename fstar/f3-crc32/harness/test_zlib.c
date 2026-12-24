/* VP-F3 bar 3: the KaRaMeL-extracted Low* CRC-32 (out/CRC32_Low.c) against the system zlib crc32().
   Every input is malloc'd at its exact size (a separate exact-size copy for each split part), so
   ASan / valgrind see any read past the end.

   usage:
     test_zlib gen <seed> <n_random> <vectors.bin>   build the named test set, check it, write it out
     test_zlib check <vectors.bin>                    re-read a test set and check every vector
     test_zlib bench <MiB> <reps>                     speed: extracted C vs zlib, best of reps
   exit 0 iff 0 mismatches.

   Test set (in this order): "123456789"; the empty input; the 256 one-byte inputs 0x00..0xFF;
   then n_random inputs: length class 40% 0..64, 40% 65..4096, 19% 4097..16384, 1% 16385..262144;
   bytes 80% uniform random, 10% all 0x00, 10% all 0xFF.
   Per vector, five checks against zlib:
     A  CRC32_Low_crc32(buf, n)                     == crc32(0, buf, n)   (one-shot; own stack table)
     B  CRC32_Low_crc32_update(T, 0, buf, n)        == crc32(0, buf, n)   (shared table)
     C  update(T, update(T, 0, a), b), buf = a ++ b == crc32(0, buf, n)   (chained, random split)
     D  update(T, s, buf, n)                        == crc32(s, buf, n)   (random start value s)
     E  the expected value stored in the file       == crc32(0, buf, n)   (check mode: file not stale)
   vectors.bin, little-endian: "CRCVEC01", u32 count, then per vector: u32 len, len bytes, u32 zlib crc. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <zlib.h>
#include "CRC32_Low.h"

static uint64_t S;
static uint64_t rnd(void) { uint64_t z = (S += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static uint32_t rn(uint32_t m) { return (uint32_t)(rnd() % m); }

static uint32_t T[256];
static long n_vec, n_bytes, n_fail;

static uint8_t *copy_exact(const uint8_t *src, size_t n) {
  uint8_t *p = malloc(n ? n : 1);           /* malloc(0) may be NULL; 1 byte is never read for n = 0 */
  if (!p) { perror("malloc"); exit(2); }
  if (n) memcpy(p, src, n);
  return p;
}

static void fail(long k, const char *what, uint32_t got, uint32_t want, size_t n) {
  n_fail++;
  if (n_fail <= 20) fprintf(stderr, "MISMATCH vector %ld (len %zu) check %s: got %08X want %08X\n", k, n, what, got, want);
}

/* run checks A-D on one input; returns zlib's crc32(0, buf, n) */
static uint32_t check_one(long k, const uint8_t *src, size_t n) {
  uint8_t *buf = copy_exact(src, n);
  uint32_t z = (uint32_t)crc32(0L, buf, (uInt)n);
  uint32_t a = CRC32_Low_crc32(buf, (uint32_t)n);
  if (a != z) fail(k, "A one-shot", a, z, n);
  uint32_t b = CRC32_Low_crc32_update(T, 0U, buf, (uint32_t)n);
  if (b != z) fail(k, "B update", b, z, n);
  size_t cut = n ? rn((uint32_t)n + 1) : 0;
  uint8_t *pa = copy_exact(src, cut), *pb = copy_exact(src + cut, n - cut);
  uint32_t c = CRC32_Low_crc32_update(T, CRC32_Low_crc32_update(T, 0U, pa, (uint32_t)cut), pb, (uint32_t)(n - cut));
  if (c != z) fail(k, "C chained", c, z, n);
  uint32_t s = (uint32_t)rnd();
  uint32_t d = CRC32_Low_crc32_update(T, s, buf, (uint32_t)n);
  uint32_t dz = (uint32_t)crc32((uLong)s, buf, (uInt)n);
  if (d != dz) fail(k, "D start value", d, dz, n);
  free(pa); free(pb); free(buf);
  n_vec++; n_bytes += (long)n;
  return z;
}

static void put32(FILE *f, uint32_t v) { uint8_t b[4] = {(uint8_t)v, (uint8_t)(v >> 8), (uint8_t)(v >> 16), (uint8_t)(v >> 24)};
  if (fwrite(b, 1, 4, f) != 4) { perror("write"); exit(2); } }
static uint32_t get32(FILE *f) { uint8_t b[4]; if (fread(b, 1, 4, f) != 4) { fprintf(stderr, "short read\n"); exit(2); }
  return (uint32_t)b[0] | (uint32_t)b[1] << 8 | (uint32_t)b[2] << 16 | (uint32_t)b[3] << 24; }

static void emit(FILE *f, long k, const uint8_t *src, size_t n) {
  uint32_t z = check_one(k, src, n);
  put32(f, (uint32_t)n);
  if (n && fwrite(src, 1, n, f) != n) { perror("write"); exit(2); }
  put32(f, z);
}

static double now(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + ts.tv_nsec * 1e-9; }

int main(int argc, char **argv) {
  CRC32_Low_crc32_init_table(T);
  printf("zlib %s (header %s)\n", zlibVersion(), ZLIB_VERSION);
  if (argc == 5 && !strcmp(argv[1], "gen")) {
    S = strtoull(argv[2], NULL, 10);
    long nr = atol(argv[3]);
    FILE *f = fopen(argv[4], "wb"); if (!f) { perror(argv[4]); return 2; }
    long count = 2 + 256 + nr;
    if (fwrite("CRCVEC01", 1, 8, f) != 8) return 2;
    put32(f, (uint32_t)count);
    long k = 0;
    const char *chk = "123456789";
    uint32_t zc = (uint32_t)crc32(0L, (const Bytef *)chk, 9);
    printf("check value: zlib crc32(\"123456789\") = %08X, Low* one-shot = %08X, standard CBF43926: %s\n",
           zc, CRC32_Low_crc32((uint8_t *)chk, 9U) /* the call only reads */, zc == 0xCBF43926U ? "yes" : "NO");
    if (zc != 0xCBF43926U || CRC32_Low_crc32((uint8_t *)chk, 9U) != 0xCBF43926U) n_fail++;
    emit(f, k++, (const uint8_t *)chk, 9);
    uint8_t one[1];
    emit(f, k++, one, 0);
    printf("empty input: zlib %08X, Low* one-shot %08X\n", (uint32_t)crc32(0L, one, 0), CRC32_Low_crc32(one, 0U));
    for (int v = 0; v < 256; v++) { one[0] = (uint8_t)v; emit(f, k++, one, 1); }
    uint8_t *src = malloc(262144); if (!src) return 2;
    long cls[4] = {0, 0, 0, 0}, pat[3] = {0, 0, 0};
    for (long r = 0; r < nr; r++) {
      uint32_t u = rn(100), n;
      if (u < 40) { n = rn(65); cls[0]++; } else if (u < 80) { n = 65 + rn(4032); cls[1]++; }
      else if (u < 99) { n = 4097 + rn(12288); cls[2]++; } else { n = 16385 + rn(245760); cls[3]++; }
      uint32_t p = rn(10);
      if (p == 0) { memset(src, 0x00, n); pat[1]++; } else if (p == 1) { memset(src, 0xFF, n); pat[2]++; }
      else { for (uint32_t i = 0; i < n; i++) src[i] = (uint8_t)rnd(); pat[0]++; }
      emit(f, k++, src, n);
    }
    free(src); fclose(f);
    printf("gen seed %s: %ld vectors (1 check string, 1 empty, 256 one-byte, %ld random: len classes %ld/%ld/%ld/%ld, "
           "patterns random/zero/ones %ld/%ld/%ld), %ld bytes, 4 checks each (A-D)\n",
           argv[2], n_vec, nr, cls[0], cls[1], cls[2], cls[3], pat[0], pat[1], pat[2], n_bytes);
  } else if (argc == 3 && !strcmp(argv[1], "check")) {
    S = 12345;
    FILE *f = fopen(argv[2], "rb"); if (!f) { perror(argv[2]); return 2; }
    char mg[8]; if (fread(mg, 1, 8, f) != 8 || memcmp(mg, "CRCVEC01", 8)) { fprintf(stderr, "bad magic\n"); return 2; }
    long count = get32(f);
    for (long k = 0; k < count; k++) {
      uint32_t n = get32(f);
      uint8_t *src = malloc(n ? n : 1); if (!src) return 2;
      if (n && fread(src, 1, n, f) != n) { fprintf(stderr, "short read\n"); return 2; }
      uint32_t want = get32(f);
      uint32_t z = check_one(k, src, n);
      if (z != want) fail(k, "E stored", want, z, n);
      free(src);
    }
    fclose(f);
    printf("check %s: %ld vectors, %ld bytes, 5 checks each (A-E)\n", argv[2], n_vec, n_bytes);
  } else if (argc == 4 && !strcmp(argv[1], "bench")) {
    size_t n = (size_t)atol(argv[2]) << 20; int reps = atoi(argv[3]);
    uint8_t *buf = malloc(n); if (!buf) return 2;
    S = 7; for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)rnd();
    double bl = 1e9, bz = 1e9; uint32_t rl = 0, rz = 0;
    for (int r = 0; r < reps; r++) {
      double t0 = now(); rl = CRC32_Low_crc32_update(T, 0U, buf, (uint32_t)n); double t1 = now();
      rz = (uint32_t)crc32(0L, buf, (uInt)n); double t2 = now();
      if (t1 - t0 < bl) bl = t1 - t0;
      if (t2 - t1 < bz) bz = t2 - t1;
    }
    if (rl != rz) n_fail++;
    printf("bench %zu MiB best of %d: Low* extracted %.1f MB/s (%.4f s), zlib %.1f MB/s (%.4f s), ratio zlib/Low* %.2fx, crc %08X %s\n",
           n >> 20, reps, n / bl / 1e6, bl, n / bz / 1e6, bz, bl / bz, rl, rl == rz ? "equal" : "DIFFERENT");
    free(buf);
  } else { fprintf(stderr, "usage: see header\n"); return 2; }
  printf("mismatches: %ld\n", n_fail);
  return n_fail ? 1 : 0;
}
