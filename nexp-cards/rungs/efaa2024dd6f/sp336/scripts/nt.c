// Spanning case: T = {e_1..e_d} + E, E a set of non-basis nonzero points of F2^d.
// With the basis in T, forms a,b,c with c = a*b on T must have coefficient vectors c = a & b, and a,b,c are
// independent iff a&b != 0, a&b != a, a&b != b.  T has NO product triple iff every such pair {a,b} is
// "violated" by some t in E: par((a&b)&t) != par(a&t) & par(b&t).
// Finds the least |E| <= M admitting a hitting set (branch and bound).  Usage: ./nt d M
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int d, npts, nsets; static int pts[130]; static u128 *V; static int best[20]; static long long nodes;
static int par(int x){ return __builtin_popcount(x)&1; }
static int pc128(u128 x){ return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64)); }
static int rec(u128 chosen, int depth, int maxd){
  nodes++;
  int bi=-1, bp=1000;
  for(int i=0;i<nsets;i++) if(!(V[i]&chosen)){ int p=pc128(V[i]); if(p<bp){bp=p;bi=i; if(p<=1) break;} }
  if(bi<0) return 1;
  if(depth==maxd || bp==0) return 0;
  u128 s=V[bi];
  for(int j=0;j<npts;j++) if((s>>j)&1){ best[depth]=pts[j]; if(rec(chosen|((u128)1<<j),depth+1,maxd)) return 1; }
  return 0;
}
int main(int argc,char**argv){
  d=atoi(argv[1]); int M=atoi(argv[2]);
  npts=0; for(int t=1;t<(1<<d);t++) if(__builtin_popcount(t)>=2) pts[npts++]=t;
  V=malloc(sizeof(u128)*(1<<(2*d))); nsets=0;
  for(int a=1;a<(1<<d);a++) for(int b=a+1;b<(1<<d);b++){ int c=a&b; if(c==0||c==a||c==b) continue;
    u128 m=0; for(int j=0;j<npts;j++){ int t=pts[j]; if(par(c&t)!=(par(a&t)&par(b&t))) m|=(u128)1<<j; }
    V[nsets++]=m; }
  printf("d=%d: %d non-basis points, %d pairs {a,b} to violate\n",d,npts,nsets);
  for(int m=0;m<=M;m++){ nodes=0; int ok=rec(0,0,m);
    printf("  |E|=%d (N=%d): %s, %lld nodes",m,d+m,ok?"EXISTS":"none",nodes);
    if(ok){ printf("; E ="); for(int i=0;i<m;i++) printf(" %d",best[i]); printf("\n"); break; } printf("\n"); fflush(stdout); }
  return 0;
}
