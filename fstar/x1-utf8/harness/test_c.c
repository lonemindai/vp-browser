/* VP-X1 C-side test (order 20261206-producer-vp-x1): runs the KaRaMeL-extracted Utf8_Low_validate on every
   record of the test set and writes one result per line ("<idx> <0|1>"). Every input is copied into a
   malloc'd buffer of EXACTLY its length (1 byte for the empty input, passed with len 0), so ASan and
   valgrind see any read past the end. Usage: test_c VEC OUT
   Also prints the count and the per-category tallies; exit 0 iff the file parsed completely. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "Utf8_Low.h"

static uint32_t rd32(const uint8_t *p) { return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24; }

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: test_c VEC OUT\n"); return 2; }
  FILE *f = fopen(argv[1], "rb"); if (!f) { perror("vec"); return 2; }
  fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
  uint8_t *all = malloc((size_t)sz); if (!all || fread(all, 1, (size_t)sz, f) != (size_t)sz) { fprintf(stderr, "read\n"); return 2; }
  fclose(f);
  if (sz < 12 || memcmp(all, "X1VEC001", 8) != 0) { fprintf(stderr, "bad magic\n"); return 2; }
  uint32_t n = rd32(all + 8); size_t p = 12;
  FILE *o = fopen(argv[2], "w"); if (!o) { perror("out"); return 2; }
  unsigned long cat_n[3] = {0, 0, 0}, cat_ok[3] = {0, 0, 0};
  for (uint32_t i = 0; i < n; i++) {
    if (p + 5 > (size_t)sz) { fprintf(stderr, "truncated at record %u\n", i); return 2; }
    uint8_t cat = all[p]; uint32_t len = rd32(all + p + 1); p += 5;
    if (cat > 2 || p + len > (size_t)sz) { fprintf(stderr, "bad record %u\n", i); return 2; }
    uint8_t *buf = malloc(len ? len : 1);
    if (!buf) { fprintf(stderr, "oom\n"); return 2; }
    memcpy(buf, all + p, len); p += len;
    bool r = Utf8_Low_validate(buf, len);
    free(buf);
    fprintf(o, "%u %d\n", i, r ? 1 : 0);
    cat_n[cat]++; cat_ok[cat] += r;
  }
  fclose(o); free(all);
  if (p != (size_t)sz) { fprintf(stderr, "trailing bytes\n"); return 2; }
  printf("C extracted validate: records %u; edge %lu (%lu valid), random %lu (%lu valid), large %lu (%lu valid)\n",
         n, cat_n[0], cat_ok[0], cat_n[1], cat_ok[1], cat_n[2], cat_ok[2]);
  return 0;
}
