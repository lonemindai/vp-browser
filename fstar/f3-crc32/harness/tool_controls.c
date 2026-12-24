/* VP-F3 tool liveness: shows that ASan and valgrind would have seen a bad access, so their 0 errors mean something.
   usage:
     tool_controls overread    calls crc32_update with len+1 on an exact-size heap buffer: breaks the Low*
                               precondition (length buf == len), so the call reads 1 byte past the block.
     tool_controls heaptable   builds the table in an exact-size heap block (256 words) and runs update over
                               4 KiB of random bytes. Clean with the proved C; with the mutant C (index mask
                               0x1FF instead of 0xFF) it reads past the 256-word block.
   Both must be reported by ASan (and by valgrind, which sees heap blocks only) when they misbehave. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include "CRC32_Low.h"

int main(int argc, char **argv) {
  if (argc != 2) return 2;
  uint32_t *t = malloc(256 * sizeof(uint32_t));
  if (!t) return 2;
  CRC32_Low_crc32_init_table(t);
  uint32_t r = 0;
  if (argv[1][0] == 'o') {
    uint8_t *b = malloc(64);
    if (!b) return 2;
    for (int i = 0; i < 64; i++) b[i] = (uint8_t)i;
    r = CRC32_Low_crc32_update(t, 0U, b, 65U);
    free(b);
  } else {
    uint8_t *b = malloc(4096);
    if (!b) return 2;
    uint32_t x = 2463534242U;
    for (int i = 0; i < 4096; i++) { x ^= x << 13; x ^= x >> 17; x ^= x << 5; b[i] = (uint8_t)x; }
    r = CRC32_Low_crc32_update(t, 0U, b, 4096U);
    free(b);
  }
  free(t);
  printf("crc %08X\n", r);
  return 0;
}
