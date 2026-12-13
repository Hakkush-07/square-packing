#include <algorithm>
#include <cstdlib>
#include <cstdio>
#include <initializer_list>
#include <cmath>
using namespace std;
using N=long long; using Z=__int128;
constexpr N K=1000000000LL, M=K/1000;
struct I{
 N l,h;
 I(N t):l(t),h(t){}
 I(N a,N b):l(a),h(b){}
};
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
I operator-(I a){return {-a.h,-a.l};}
I operator*(I a,I b){
 auto x={(Z)a.l*b.l,(Z)a.l*b.h,(Z)a.h*b.l,(Z)a.h*b.h};
 return {N((*min_element(x.begin(),x.end())-K+1)/K),N((*max_element(x.begin(),x.end())+K-1)/K)};
}
I operator/(I a,I b){
 if(b.l<=0)abort();
 return {N((Z)a.l*K/(a.l>=0?b.h:b.l))-1,N((Z)a.h*K/(a.h>=0?b.l:b.h))+1};
}
I mag(I x){return {max({0LL,x.l,-x.h}),max(x.h,-x.l)};}
I sq(I x){I a=mag(x);return a*a;}
N root(N u){
 N t=(N)sqrt((double)u*K);
 while((Z)t*t>(Z)u*K)t--;
 while((Z)(t+1)*(t+1)<=(Z)u*K)t++;
 return t;
}
I rt(I x){return {root(max(0LL,x.l)),root(max(0LL,x.h))+1};}
N nodes=0,depth=0;
bool done(I j,I R,I H,I g){
 I r=R*j,k=sq(j)*H;
 if(mag(k).l>=200*M)return true;
 k.l=max(k.l,-200*M);k.h=min(k.h,200*M);
 I F=K-sq(k),p=rt(F-sq(r)),B=rt(F-sq(g));
 if(p.h<=360*M)return true;
 p.l=max(p.l,360*M);
 I S=(R*B+p*j*H*g)/F, c=(p*B-r*k*g)/F;
 I Q=(S*g-p*j*H)/B,h=-(c*g+r*k)/B;
 I D=(sq(R)+sq(j)*sq(H))*(K-r)/(K+p)+(p*r*B*sq(H)/(K+B)-p*R*sq(g)/(K+B)/I(j.h)+500*M*(sq(p)-sq(r))*H*g)/F-180*M*sq(R)-400*M*mag(H);
 if(D.h<=0)return true;
 if(c.l<500*M||r.h>750*M)return false;
 for(int A:{430,380,350,320,280,250,220,190,160,130,100,70,450,470,410,395,365,335}){
  I a=(A*M)*R;
  I b=510*M*sq(a);
  if((j*a).h>260*M)continue;
  if((p*(S*a-p*b)).l<D.h)continue;
  if((p*(500*M*S-p*a-Q*(500*M-I(0,(sq(j)*b).h)))-j*D).l<0)continue;
  if((R*(500*M*c-180*M*r-r*j*a-h*(500*M-I(0,(sq(j)*b).h)))-j*D).l<0)continue;
  return true;
 }
 return false;
}
void visit(I j,I R,I H,I g,int d=0){
 ++nodes;depth=max(depth,N(d));
 if(done(j,R,H,g))return;
 I w[]={j,R,H,g};
 int k=0;
 for(int t=1;t<4;t++)if(w[t].h-w[t].l>w[k].h-w[k].l)k=t;
 I f=w[k];N m=f.l+(f.h-f.l)/2;
 if(m==f.l||d>78){
  for(auto x:w)printf("[%lld,%lld] ",x.l,x.h);
  puts("unresolved");exit(1);
 }
 w[k].h=m;visit(w[0],w[1],w[2],w[3],d+1);
 w[k]=I(m,f.h);visit(w[0],w[1],w[2],w[3],d+1);
}
int main(){
 I j(0,K),g(-400*M,400*M);
 visit(j,K,{-K,K},g);
 for(int s:{-1,1})visit(j,{0,K},s*K,g);
 printf("arc passed %lld boxes to depth %lld\n",nodes,depth);
}
