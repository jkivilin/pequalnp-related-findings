#include <stdio.h>
#include <stdint.h>
int main(void){ static unsigned char A[65536], T[65536]; FILE*f=fopen("A.bin","rb"); fread(A,1,65536,f); fclose(f);
 for(int t=0;t<65536;t++) T[t]=255;
 for(uint32_t a=0;a<65536;a++){ unsigned ca=A[a]; for(uint32_t b=a;b<65536;b++){ unsigned c=1+ca+A[b]; uint16_t t=a&b; if(c<T[t]){T[t]=c;T[(uint16_t)~t]=c;} } }
 f=fopen("tree.bin","wb"); fwrite(T,1,65536,f); fclose(f); return 0; }
