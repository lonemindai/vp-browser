/* VP-F2 fuzz harness. Drives the KaRaMeL-extracted C (RingBuf.c, TLV.c) on N pseudo-random inputs per
   target and compares every result with an independent C reference written here (not extracted).
   Inputs are malloc'd at their exact size so ASan / valgrind see any read past the end.
   usage: fuzz <seed> <n_per_target>     exit 0 iff 0 mismatches. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "RingBuf.h"
#include "TLV.h"

static uint64_t S;
static uint64_t rnd(void) { uint64_t z = (S += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static uint32_t rn(uint32_t m) { return (uint32_t)(rnd() % m); }

/* ---- reference TLV parser: returns count or -1, xor in *x ---- */
static long ref_parse(const uint8_t *b, size_t n, uint8_t *x) {
  size_t p = 0; long c = 0; uint8_t acc = 0;
  while (p < n) {
    if (n - p < 3) return -1;
    size_t l = ((size_t)b[p + 1] << 8) | b[p + 2];
    if (n - p - 3 < l) return -1;
    for (size_t i = 0; i < l; i++) acc ^= b[p + 3 + i];
    p += 3 + l; c++;
  }
  *x = acc; return c;
}

/* ---- reference FIFO model ---- */
typedef struct { uint8_t q[4096]; size_t h, n, cap; } model;
static size_t ref_ops(size_t cap, const uint8_t *ops, size_t n, uint8_t *out) {
  model m; m.h = 0; m.n = 0; m.cap = cap; size_t k = 0;
  for (size_t i = 0; i < n; i++) {
    if (ops[i] >= 0x80) { if (m.n) { out[k++] = m.q[m.h]; m.h++; m.n--; } }
    else if (m.n < m.cap) { m.q[m.h + m.n] = ops[i]; m.n++; }
  }
  return k;
}

static uint8_t *gen_tlv(size_t *len_out, int *kind) {
  size_t cap = 4096; uint8_t *buf = malloc(cap); size_t n = 0;
  int mode = (int)rn(4);
  *kind = mode;
  if (mode == 0) { n = rn(300); for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)rnd(); }
  else {
    uint32_t recs = rn(9);
    for (uint32_t r = 0; r < recs; r++) {
      uint32_t l = (rn(8) == 0) ? rn(700) : rn(65);
      if (n + 3 + l > cap) break;
      buf[n] = (uint8_t)rnd(); buf[n + 1] = (uint8_t)(l >> 8); buf[n + 2] = (uint8_t)l;
      for (uint32_t i = 0; i < l; i++) buf[n + 3 + i] = (uint8_t)rnd();
      n += 3 + l;
    }
    if (mode == 2 && n > 0) {               /* mutate: flip, truncate or extend */
      uint32_t m = rn(3);
      if (m == 0) buf[rn((uint32_t)n)] ^= (uint8_t)(1u << rn(8));
      else if (m == 1) n -= 1 + rn((uint32_t)(n < 5 ? n : 5));
      else { uint32_t e = 1 + rn(4); for (uint32_t i = 0; i < e && n < cap; i++) buf[n++] = (uint8_t)rnd(); }
    }
    if (mode == 3 && n >= 3) {              /* lie in one length field */
      size_t p = 0; while (p + 3 <= n) { size_t l = ((size_t)buf[p + 1] << 8) | buf[p + 2];
        if (rn(3) == 0) { buf[p + 1] = (uint8_t)rnd(); buf[p + 2] = (uint8_t)rnd(); break; }
        if (n - p - 3 < l) break;
        p += 3 + l;
      }
    }
  }
  uint8_t *exact = malloc(n ? n : 1);       /* exact size: any overread hits the redzone */
  memcpy(exact, buf, n); free(buf); *len_out = n; return exact;
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: fuzz <seed> <n_per_target>\n"); return 2; }
  S = strtoull(argv[1], 0, 10); long N = strtol(argv[2], 0, 10);
  long bad = 0, ok = 0, mal = 0, kinds[4] = {0}, rb_stack = 0, rb_heap = 0, rb_api = 0, popped = 0, fullhits = 0;
  uint64_t inbytes = 0;
  /* closed stack test with a proved value */
  if (RingBuf_test_stack() != 33) { printf("test_stack != 33\n"); bad++; }
  /* ---- target 1: TLV parser ---- */
  for (long t = 0; t < N; t++) {
    size_t n; int kind; uint8_t *b = gen_tlv(&n, &kind); kinds[kind]++; inbytes += n;
    uint8_t *ox = malloc(1); ox[0] = 0xAA; uint8_t rx = 0;
    uint32_t r = TLV_parse(b, (uint32_t)n, ox);
    long e = ref_parse(b, n, &rx);
    if (e < 0) { mal++; if (r != 0xFFFFFFFFu || ox[0] != 0xAA) { bad++; printf("tlv mismatch t=%ld (malformed)\n", t); } }
    else { ok++; if (r != (uint32_t)e || ox[0] != rx) { bad++; printf("tlv mismatch t=%ld\n", t); } }
    free(ox); free(b);
  }
  /* ---- target 2: ring buffer, stack and heap interpreters + direct heap API ---- */
  for (long t = 0; t < N; t++) {
    uint32_t cap = 1 + rn(64); size_t n = rn(400);
    uint8_t *ops = malloc(n ? n : 1); uint8_t *o1 = malloc(n ? n : 1), *o2 = malloc(n ? n : 1), *o3 = malloc(n ? n : 1);
    int bias = (int)rn(3);                  /* 0: push-heavy, 1: pop-heavy, 2: even */
    for (size_t i = 0; i < n; i++) { uint8_t v = (uint8_t)rnd(); uint32_t q = rn(10);
      int pop = bias == 0 ? q < 3 : bias == 1 ? q < 7 : q < 5; ops[i] = pop ? (v | 0x80) : (v & 0x7F); }
    inbytes += n;
    size_t ke = ref_ops(cap, ops, n, o3);
    uint32_t k1 = RingBuf_run_stack(cap, ops, (uint32_t)n, o1); rb_stack++;
    uint32_t k2 = RingBuf_run_heap(cap, ops, (uint32_t)n, o2); rb_heap++;
    if (k1 != ke || memcmp(o1, o3, ke)) { bad++; printf("ring stack mismatch t=%ld\n", t); }
    if (k2 != ke || memcmp(o2, o3, ke)) { bad++; printf("ring heap mismatch t=%ld\n", t); }
    popped += (long)ke;
    /* direct API: the caller honours the proved preconditions (push only if !full, pop only if !empty) */
    RingBuf_rb r = RingBuf_rb_create_heap(cap); size_t k = 0;
    for (size_t i = 0; i < n; i++) {
      if (ops[i] >= 0x80) { if (!RingBuf_rb_empty(r)) { uint8_t x = RingBuf_rb_pop(r); if (k >= ke || x != o3[k]) { bad++; printf("ring api mismatch t=%ld\n", t); break; } k++; } }
      else if (!RingBuf_rb_full(r)) RingBuf_rb_push(r, ops[i]); else fullhits++;
    }
    if (k != ke) { bad++; printf("ring api count mismatch t=%ld\n", t); }
    RingBuf_rb_free(r); rb_api++;
    free(ops); free(o1); free(o2); free(o3);
  }
  printf("seed=%s n_per_target=%ld\n", argv[1], N);
  printf("tlv inputs=%ld (random=%ld wellformed=%ld mutated=%ld lying-length=%ld) parsed_ok=%ld malformed=%ld\n",
         N, kinds[0], kinds[1], kinds[2], kinds[3], ok, mal);
  printf("ring inputs=%ld (stack runs=%ld heap runs=%ld api runs=%ld) bytes_popped=%ld push_refused_full=%ld\n",
         N, rb_stack, rb_heap, rb_api, popped, fullhits);
  printf("total inputs=%ld input_bytes=%llu mismatches=%ld\n", 2 * N, (unsigned long long)inbytes, bad);
  printf("RESULT %s\n", bad ? "FAIL" : "PASS");
  return bad ? 1 : 0;
}
