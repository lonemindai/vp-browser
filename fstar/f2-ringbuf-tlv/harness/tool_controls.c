/* Shows ASan and valgrind are alive on THIS harness setup: call the extracted TLV_parse with len one byte
   longer than the allocation (a caller breaking the proved precondition length b == len).
   The input is a header claiming 1 value byte that is not there in the allocation. Expected: ASan
   heap-buffer-overflow READ in TLV_xor_buf / TLV_parse; valgrind "Invalid read of size 1". */
#include <stdio.h>
#include <stdlib.h>
#include "TLV.h"
int main(void) {
  uint8_t *b = malloc(3); b[0] = 7; b[1] = 0; b[2] = 1;   /* record header says 1 value byte follows */
  uint8_t x = 0;
  uint32_t r = TLV_parse(b, 4, &x);                       /* lie: len 4 > allocation 3 */
  printf("r=%u x=%u\n", r, x);
  free(b); return 0;
}
