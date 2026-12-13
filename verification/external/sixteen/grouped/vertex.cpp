// Fraction-free certificate for the grouped-corner lemma.
// Outward arithmetic in units of 10^-8. The analytic argument treats B <= 1/20.
#include <algorithm>
#include <cstdlib>
#include <cstdio>
using namespace std;
using N=long long;
constexpr N D=100000000;
struct I {N a,b; I(N x):a(x),b(x){} I(N l,N u):a(l),b(u){}};
I operator+(I x,I y){return {x.a+y.a,x.b+y.b};}
I operator-(I x,I y){return {x.a-y.b,x.b-y.a};}
I operator*(I x,I y){
 auto t={x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b};
 return {(*min_element(t.begin(),t.end())-D+1)/D,(*max_element(t.begin(),t.end())+D-1)/D};
}
I ab(I x){return {max({0LL,x.a,-x.b}),max(x.b,-x.a)};}
N trig(N t,bool sine){
 N num=sine?2*t*D:D*D-t*t;
 return (__int128)D*num/(D*D+t*t);
}
I sn(I x){return {trig(x.a,true),trig(x.b,true)+1};}
I cs(I x){return {trig(x.b,false),trig(x.a,false)+1};}
bool proved(I x,I y,I z){
 I p=cs(x),s=sn(x),A=cs(y),B=sn(y),U=cs(z),V=sn(z);
 if(B.b<=D/20 || p.b<(s*A).a || B.a>A.b) return true;
 I f=D/2,t=D/10,one=D;
 I h=f*(U+V),r=one+p,delta=t*(s+p*B);
 if((delta*r).a>=s.b)return true;
 I mx=s*U,my=B*V-p*A*U,mz=p*B*U+A*V;
 I lx=s*V,ly=0-p*A*V-B*U,lz=p*B*V-A*U;
 I d=one-f*(s*A+ab(my)+ab(ly));
 I kr=h*r-s,lr=p*h*r*r+f*s*s*s,hr=A*lr-d*r*r;
 if(hr.a>=(B*r*r*(h-t*(A+B))).b)return true;
 I mult=B*r*r;
 if((U*kr*B*r+V*hr+mult*(f+t*(mx+my)-f*mz)).a<0)return false;
 if(lz.b>=0&&(kr-r*U*(f-t*(mx+mz))+V*r*(f+t*(lx+ly)-f*lz)).a<0)return false;
 if(lz.a<=0&&(mult*(f-V*(h-delta)-t*(lx+ly)+f*lz)+U*hr).a<0)return false;
 return true;
}
long long n=0;int depth=0;
void visit(I x,I y,I z,int level=0){
 ++n;depth=max(depth,level);
 if(proved(x,y,z))return;
 I b[]={x,y,z};I &v=b[level%3];
 N l=v.a,u=v.b,m=(l+u)/2;
 if(m==l){fprintf(stderr,"Unresolved box.\n");exit(1);}
 v={l,m};visit(b[0],b[1],b[2],level+1);
 v={m,u};visit(b[0],b[1],b[2],level+1);
}
int main(){
 visit({0,D},{0,D},{0,D});
 printf("Vertex certificate passed %lld boxes, depth %d\n",n,depth);
}
