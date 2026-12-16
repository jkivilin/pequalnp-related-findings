// Local search for the spanning case (see nt.c): find E of size m hitting all pair-violation sets.
// Usage: ./ls d m seed iters     prints the best number of unhit pairs reached and E when it is 0.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int d,npts,nsets; static int *pts; static unsigned char *M; static int *cnt;
static int par(int x){ return __builtin_popcount(x)&1; }
int main(int argc,char**argv){
  d=atoi(argv[1]); int m=atoi(argv[2]); srand(atoi(argv[3])); long iters=atol(argv[4]);
  pts=malloc(sizeof(int)<<d); npts=0; for(int t=1;t<(1<<d);t++) if(__builtin_popcount(t)>=2) pts[npts++]=t;
  long cap=1L<<(2*d-1); int *A=malloc(sizeof(int)*cap),*B=malloc(sizeof(int)*cap); nsets=0;
  for(int a=1;a<(1<<d);a++) for(int b=a+1;b<(1<<d);b++){ int c=a&b; if(c==0||c==a||c==b) continue; A[nsets]=a;B[nsets]=b;nsets++; }
  M=malloc((size_t)nsets*npts);
  for(int s=0;s<nsets;s++){ int a=A[s],b=B[s],c=a&b; for(int j=0;j<npts;j++){ int t=pts[j]; M[(size_t)s*npts+j]=(par(c&t)!=(par(a&t)&par(b&t))); } }
  cnt=calloc(nsets,sizeof(int)); int *E=malloc(sizeof(int)*m); char *in=calloc(npts,1);
  for(int i=0;i<m;i++){ int j; do j=rand()%npts; while(in[j]); in[j]=1; E[i]=j; for(int s=0;s<nsets;s++) cnt[s]+=M[(size_t)s*npts+j]; }
  int unhit=0; for(int s=0;s<nsets;s++) if(!cnt[s]) unhit++;
  int bestu=unhit; int *loss=malloc(sizeof(int)*m);
  for(long it=0; it<iters && unhit>0; it++){
    int s0; int tries=0; do { s0=rand()%nsets; tries++; } while(cnt[s0] && tries<100000);
    if(cnt[s0]){ for(s0=0;s0<nsets&&cnt[s0];s0++); }
    int j; do j=rand()%npts; while(!M[(size_t)s0*npts+j]);          // a point hitting s0 (not in E since s0 is unhit)
    for(int i=0;i<m;i++) loss[i]=0;
    for(int s=0;s<nsets;s++){ const unsigned char*r=M+(size_t)s*npts; if(cnt[s]==1 && !r[j]){ for(int i=0;i<m;i++) if(r[E[i]]){ loss[i]++; break; } } }
    int bi=0; for(int i=1;i<m;i++) if(loss[i]<loss[bi] || (loss[i]==loss[bi] && (rand()&1))) bi=i;
    int q=E[bi]; in[q]=0; in[j]=1; E[bi]=j; unhit=0;
    for(int s=0;s<nsets;s++){ const unsigned char*r=M+(size_t)s*npts; cnt[s]+=r[j]-r[q]; if(!cnt[s]) unhit++; }
    if(unhit<bestu) bestu=unhit;
  }
  printf("d=%d N=%d (|E|=%d) sets=%d: best unhit %d",d,d+m,m,nsets,bestu);
  if(unhit==0){ printf("; E ="); for(int i=0;i<m;i++) printf(" %d",pts[E[i]]); }
  printf("\n"); return 0;
}
