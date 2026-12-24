/* Corpus dumper: reads the expected results straight from http-parser's test.c tables. */
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include "http_parser.h"
static FILE *simple_out;
static void hex(FILE *f, const char *s, size_t n){ fputc('"',f); for(size_t i=0;i<n;i++) fprintf(f,"%02x",(unsigned char)s[i]); fputc('"',f); }
static void dump_simple(const char *buf, enum http_errno e, enum http_parser_type t){
  if(!simple_out) return;
  fprintf(simple_out,"{\"kind\":\"simple\",\"type\":%d,\"err\":\"%s\",\"raw\":",(int)t,http_errno_name(e));
  hex(simple_out,buf,strlen(buf)); fprintf(simple_out,"}\n");
}
#define main orig_main
#include "test_dump.c"
#undef main
static void dump_msg(FILE *f, const struct message *m, int idx){
  fprintf(f,"{\"kind\":\"message\",\"idx\":%d,\"name\":",idx); hex(f,m->name,strlen(m->name));
  fprintf(f,",\"type\":%d,\"raw\":",(int)m->type); hex(f,m->raw,strlen(m->raw));
  fprintf(f,",\"method\":\"%s\",\"status_code\":%d,\"response_status\":",http_method_str(m->method),m->status_code); hex(f,m->response_status,strlen(m->response_status));
  fprintf(f,",\"url\":"); hex(f,m->request_url,strlen(m->request_url));
  size_t bl = m->body_size ? m->body_size : strlen(m->body);
  fprintf(f,",\"body\":"); hex(f,m->body,bl);
  fprintf(f,",\"http_major\":%d,\"http_minor\":%d,\"headers\":[",m->http_major,m->http_minor);
  for(int i=0;i<m->num_headers;i++){ if(i) fputc(',',f); fputc('[',f); hex(f,m->headers[i][0],strlen(m->headers[i][0])); fputc(',',f); hex(f,m->headers[i][1],strlen(m->headers[i][1])); fputc(']',f);}
  fprintf(f,"],\"num_chunks_complete\":%d,\"chunk_lengths\":[",m->num_chunks_complete);
  for(int i=0;i<m->num_chunks_complete-1 && i<MAX_CHUNKS;i++){ if(i) fputc(',',f); fprintf(f,"%d",m->chunk_lengths[i]); }
  fprintf(f,"],\"upgrade\":"); if(m->upgrade) hex(f,m->upgrade,strlen(m->upgrade)); else fprintf(f,"null");
  fprintf(f,",\"message_complete_on_eof\":%d,\"allow_chunked_length\":%d,\"should_keep_alive\":%d}\n",m->message_complete_on_eof,m->allow_chunked_length,m->should_keep_alive);
}
int main(int argc, char **argv){
  FILE *f=fopen(argv[1],"w");
  for(size_t i=0;i<ARRAY_SIZE(requests);i++) dump_msg(f,&requests[i],(int)i);
  for(size_t i=0;i<ARRAY_SIZE(responses);i++) dump_msg(f,&responses[i],(int)i);
  fclose(f);
  simple_out=fopen(argv[2],"w");
  int rc=orig_main();   /* runs the whole original test suite; every test_simple call is logged first */
  fclose(simple_out);
  fprintf(stderr,"orig_main rc=%d\n",rc);
  return rc;
}
