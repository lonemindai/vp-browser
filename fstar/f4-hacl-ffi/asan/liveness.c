/* Sanitizer liveness control: one heap read 1 byte past an 8-byte block. ASan and valgrind must both report it. */
#include <stdlib.h>
#include <stdio.h>
int main(void) { volatile unsigned char *b = malloc(8); for (int i = 0; i < 8; i++) b[i] = (unsigned char)i; int x = b[8]; printf("read %d\n", x); free((void*)b); return 0; }
