/* VP-F4 bar 5: the same vector files (NIST SHA256 Short/Long/Monte, evidence/rfc8439_vectors.txt) through
   the same HACL* C (hacl-star f557259), compiled with ASan+UBSan. Each buffer is malloc'd at its exact size
   (no slack) so an out-of-bounds read or write by HACL* is caught. Not a test of the Lean shim. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "Hacl_Hash_SHA2.h"
#include "Hacl_AEAD_Chacha20Poly1305.h"
static int pass, fail;
static uint8_t *unhex(const char *s, size_t *n) {
  size_t L = strlen(s); while (L && (s[L-1] == '\n' || s[L-1] == '\r' || s[L-1] == ' ')) L--;
  *n = L / 2; uint8_t *b = malloc(*n ? *n : 1);
  for (size_t i = 0; i < *n; i++) { unsigned v; sscanf(s + 2*i, "%2x", &v); b[i] = (uint8_t)v; }
  return b;
}
static uint8_t *exact(const uint8_t *src, size_t n) { uint8_t *b = malloc(n ? n : 1); if (n) memcpy(b, src, n); return b; }
static void msgfile(const char *path) {
  FILE *f = fopen(path, "r"); if (!f) { perror(path); fail++; return; }
  static char line[1 << 20]; size_t len = 0; uint8_t *msg = NULL; size_t mn = 0; int p0 = pass, f0 = fail;
  while (fgets(line, sizeof line, f)) {
    if (!strncmp(line, "Len = ", 6)) len = strtoul(line + 6, 0, 10);
    else if (!strncmp(line, "Msg = ", 6)) { free(msg); uint8_t *t = unhex(line + 6, &mn); msg = exact(t, len / 8); free(t); }
    else if (!strncmp(line, "MD = ", 5)) {
      size_t dn; uint8_t *want = unhex(line + 5, &dn); uint8_t *out = malloc(32);
      Hacl_Hash_SHA2_hash_256(out, msg, (uint32_t)(len / 8));
      if (dn == 32 && !memcmp(out, want, 32)) pass++; else { fail++; printf("FAIL %s Len=%zu\n", path, len); }
      free(out); free(want);
    }
  }
  free(msg); fclose(f); printf("%s: pass %d fail %d\n", path, pass - p0, fail - f0);
}
static void monte(const char *path) {
  FILE *f = fopen(path, "r"); if (!f) { perror(path); fail++; return; }
  char line[512]; uint8_t md[3][32]; int p0 = pass, f0 = fail;
  while (fgets(line, sizeof line, f)) {
    if (!strncmp(line, "Seed = ", 7)) { size_t n; uint8_t *s = unhex(line + 7, &n); for (int k = 0; k < 3; k++) memcpy(md[k], s, 32); free(s); }
    else if (!strncmp(line, "MD = ", 5)) {
      for (int i = 0; i < 1000; i++) {
        uint8_t *m = malloc(96); memcpy(m, md[0], 32); memcpy(m + 32, md[1], 32); memcpy(m + 64, md[2], 32);
        uint8_t *o = malloc(32); Hacl_Hash_SHA2_hash_256(o, m, 96);
        memcpy(md[0], md[1], 32); memcpy(md[1], md[2], 32); memcpy(md[2], o, 32); free(m); free(o);
      }
      size_t n; uint8_t *w = unhex(line + 5, &n);
      if (!memcmp(w, md[2], 32)) pass++; else fail++;
      free(w); for (int k = 0; k < 2; k++) memcpy(md[k], md[2], 32);
    }
  }
  fclose(f); printf("%s: pass %d fail %d (Monte checkpoints)\n", path, pass - p0, fail - f0);
}
static void rfc(const char *path) {
  FILE *f = fopen(path, "r"); if (!f) { perror(path); fail++; return; }
  static char line[8192]; uint8_t *v[6] = {0}; size_t vn[6] = {0}; const char *keys[6] = {"key ", "nonce ", "aad ", "pt ", "ct ", "tag "};
  int p0 = pass, f0 = fail, nvec = 0;
  for (;;) {
    char *r = fgets(line, sizeof line, f);
    if (!r || !strncmp(line, "vector ", 7) || !strncmp(line, "end", 3)) {
      if (v[0]) {
        nvec++; size_t n = vn[3];
        uint8_t *ct = malloc(n ? n : 1), *tag = malloc(16), *pt = malloc(n ? n : 1);
        Hacl_AEAD_Chacha20Poly1305_encrypt(ct, tag, v[3], (uint32_t)n, v[2], (uint32_t)vn[2], v[0], v[1]);
        if (!memcmp(ct, v[4], n) && !memcmp(tag, v[5], 16)) pass++; else fail++;
        if (Hacl_AEAD_Chacha20Poly1305_decrypt(pt, v[4], (uint32_t)n, v[2], (uint32_t)vn[2], v[0], v[1], v[5]) == 0 && !memcmp(pt, v[3], n)) pass++; else fail++;
        v[5][0] ^= 1;
        if (Hacl_AEAD_Chacha20Poly1305_decrypt(pt, v[4], (uint32_t)n, v[2], (uint32_t)vn[2], v[0], v[1], v[5]) == 1) pass++; else fail++;
        v[5][0] ^= 1;
        free(ct); free(tag); free(pt); for (int k = 0; k < 6; k++) { free(v[k]); v[k] = NULL; }
      }
      if (!r || !strncmp(line, "end", 3)) break; else continue;
    }
    for (int k = 0; k < 6; k++) if (!strncmp(line, keys[k], strlen(keys[k]))) v[k] = unhex(line + strlen(keys[k]), &vn[k]);
  }
  fclose(f); printf("%s: vectors %d pass %d fail %d (encrypt ct+tag, decrypt, tampered tag rejected)\n", path, nvec, pass - p0, fail - f0);
}
int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: vec_asan NIST_DIR RFC_VECTORS\n"); return 2; }
  char p[4096];
  snprintf(p, sizeof p, "%s/SHA256ShortMsg.rsp", argv[1]); msgfile(p);
  snprintf(p, sizeof p, "%s/SHA256LongMsg.rsp", argv[1]); msgfile(p);
  snprintf(p, sizeof p, "%s/SHA256Monte.rsp", argv[1]); monte(p);
  rfc(argv[2]);
  printf("TOTAL pass %d fail %d\n", pass, fail);
  return fail ? 1 : 0;
}
