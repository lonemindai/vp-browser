/* Shared input loader: one hex-encoded input per line (the same file httpparse reads). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef struct { unsigned char *p; size_t n; } buf_t;
static int hv(int c){ return c<='9'? c-'0' : (c|32)-'a'+10; }
static buf_t *load(const char *path, size_t *count){
  FILE *f=fopen(path,"r"); if(!f){perror(path);exit(2);}
  size_t cap=256,k=0; buf_t *v=malloc(cap*sizeof *v); char *line=NULL; size_t lc=0; ssize_t L;
  while((L=getline(&line,&lc,f))>0){ while(L&&(line[L-1]=='\n'||line[L-1]=='\r')) line[--L]=0; if(!L) continue;
    if(k==cap){cap*=2; v=realloc(v,cap*sizeof *v);} v[k].n=L/2; v[k].p=malloc(v[k].n+1);
    for(size_t i=0;i<v[k].n;i++) v[k].p[i]=hv(line[2*i])*16+hv(line[2*i+1]); k++; }
  fclose(f); *count=k; return v; }
static uint64_t now_ns(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return (uint64_t)t.tv_sec*1000000000ull+t.tv_nsec; }
