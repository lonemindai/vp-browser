/* VP-X1 tool liveness (order 20261206-producer-vp-x1): the sanitizers must catch a read the proof forbids.
   mode overread: Utf8_Low_validate(buf, 65) on a 64-byte heap allocation, i.e. a caller breaking the proved
   precondition B.length buf == len. ASan must report heap-buffer-overflow; valgrind must report an invalid read.
   mode clean:    the same buffer with the correct length 64 (control: must be clean). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "Utf8_Low.h"

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: tool_controls overread|clean\n"); return 2; }
  uint8_t *buf = malloc(64);
  if (!buf) return 2;
  memset(buf, 'a', 64);
  uint32_t len = strcmp(argv[1], "overread") == 0 ? 65U : 64U;
  bool r = Utf8_Low_validate(buf, len);
  printf("validate(len %u) = %d\n", len, r ? 1 : 0);
  free(buf);
  return 0;
}
