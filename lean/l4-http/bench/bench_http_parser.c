/* Throughput of nodejs/http-parser (C) on the corpus file; callbacks that touch every span. */
#include "common.h"
#include "http_parser.h"
static size_t sink;
static int on_span(http_parser *p, const char *at, size_t len){ (void)p; sink += len + (unsigned char)at[0]; return 0; }
static int on_ev(http_parser *p){ (void)p; sink++; return 0; }
int main(int argc,char**argv){
  size_t n; buf_t *in=load(argv[1],&n); long passes=atol(argv[2]); size_t bytes=0; for(size_t i=0;i<n;i++) bytes+=in[i].n;
  http_parser_settings s; memset(&s,0,sizeof s);
  s.on_url=on_span; s.on_status=on_span; s.on_header_field=on_span; s.on_header_value=on_span; s.on_body=on_span;
  s.on_message_begin=on_ev; s.on_headers_complete=on_ev; s.on_message_complete=on_ev;
  long ok=0; http_parser p; uint64_t t0=now_ns();
  for(long r=0;r<passes;r++) for(size_t i=0;i<n;i++){
    http_parser_init(&p,HTTP_BOTH); size_t used=http_parser_execute(&p,&s,(const char*)in[i].p,in[i].n);
    if(!p.upgrade && used==in[i].n) http_parser_execute(&p,&s,NULL,0);
    if(HTTP_PARSER_ERRNO(&p)==HPE_OK) ok++; }
  uint64_t t1=now_ns();
  printf("inputs=%zu bytes_per_pass=%zu passes=%ld ok_parses=%ld ns=%llu sink=%zu\n",n,bytes,passes,ok,(unsigned long long)(t1-t0),sink%7);
  return 0; }
