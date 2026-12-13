#include <iostream>
#include <cmath>
#include <algorithm>
#include <cstdio>
using namespace std;
using N=long long;
constexpr N K=10000000,H=K/2;
struct I{N l,h;I(){}I(N x):l(x),h(x){}I(N l,N h):l(l),h(h){}};
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
I operator-(I a){return {-a.h,-a.l};}
I operator*(I a,I b){auto q={a.l*b.l,a.h*b.l,a.l*b.h,a.h*b.h};return {(*min_element(q.begin(),q.end())-K+1)/K,(*max_element(q.begin(),q.end())+K-1)/K};}
I mag(I a){return {max({0LL,a.l,-a.h}),max(a.h,-a.l)};}
N sn(N x){return (__int128)2*x*K*K/(K*K+x*x);}
N cs(N x){return (__int128)(K*K-x*x)*K/(K*K+x*x);}
I S(I a){return {sn(a.l),sn(a.h)+1};}
I C(I a){return {cs(a.h),cs(a.l)+1};}
I signum(int s,I x){return s==1?x:-x;}
struct P{N x,y,z;constexpr P(N a,N b,N c):x(a*(K/1000)),y(b*(K/1000)),z(c*(K/1000)){}};
P opts[]={
{-1000,-500,0},
{-1000,0,-500},
{-1000,0,500},
{-1000,500,0},
{-500,-500,-500},
{-500,-500,500},
{0,-500,0}
};
P shifts[]={
{0,600,-600},
{0,600,600},
{100,500,-600},
{100,500,600},
{100,600,-500},
{100,600,500}
};
P pts[]={
{-1000,0,0},
{-500,-500,0},
{-500,0,-500},
{-500,0,500},
{-500,500,-500},
{-500,500,0},
{0,0,-500},
{0,0,500},
{0,500,0},
 {-500,500,500}
};
P req[3]={{0,0,0},{0,0,0},{0,0,0}};
constexpr int nmax=sizeof(pts)/sizeof(P);
int n;
N dst(P x,P y){return (x.x-y.x)*(x.x-y.x)+(x.y-y.y)*(x.y-y.y)+(x.z-y.z)*(x.z-y.z);}
bool near[nmax][nmax];
struct Box{N l[3],h[3];unsigned long long high[3],low[3];};
long long nt=0;
static_assert(nmax<=64);
int mode;
struct Problem{
 I X[3],Y[3],Z[3];
 I val[nmax][3];unsigned long long block[nmax];
 bool rec(Box b){
  nt++;
  int best=1000,kbest=-1,ms=0;
  for(int k=0;k<n;k++){
    bool ok=false;int mask=0;
    for(int i=0;i<3;i++){
      auto q=val[k][i];
      if((b.high[i]>>k&1)||(b.low[i]>>k&1)){ok=true;break;}
      if(q.l<0&&b.l[i]+q.l<0&&!(block[k]&b.high[i]))mask|=1<<i;
      if(q.h>0&&b.h[i]+q.h>K&&!(block[k]&b.low[i]))mask|=8<<i;
    }
    if(ok)continue;
    if(!mask)return false;
    int count=__builtin_popcount(mask);
    if(count<best){best=count;kbest=k;ms=mask;}
  }
  if(kbest<0)return true;
  int k=kbest;
  for(int i=0;i<3;i++){
    if(ms>>i&1){Box t=b;t.h[i]=min(t.h[i],-val[k][i].l);t.low[i]|=1ULL<<k;if(rec(t))return true;}
    if(ms>>(i+3)&1){Box t=b;t.l[i]=max(t.l[i],K-val[k][i].h);t.high[i]|=1ULL<<k;if(rec(t))return true;}
  }
  return false;
 }
 bool possible(I a,I b,I g,int sx,int sy,int e) {
    I c=C(a),s=S(a), A=signum(sx,C(b)), B=signum(sy,S(b)),U=C(g),V=S(g);
    Y[0]=c;Y[1]=s*U;Y[2]=s*V;
    X[0]=s*A;X[1]=-c*A*U-signum(e,B*V);X[2]=-c*A*V+signum(e,B*U);
    Z[0]=s*B;Z[1]=-c*B*U+signum(e,A*V);Z[2]=-c*B*V-signum(e,A*U);
    if(Y[0].h<Y[1].l)return false;
    Box init{};
    for(int i=0;i<3;i++){
      init.h[i]=K;
      for(P p:req){
       I w=X[i]*p.x+Y[i]*p.y+Z[i]*p.z;
       init.l[i]=max(init.l[i],-w.h);init.h[i]=min(init.h[i],K-w.l);
      }
      if(init.l[i]>init.h[i])return false;
    }
    for(int k=0;k<n;k++){
      block[k]=0;
      for(int j=0;j<n;j++)if(near[k][j])block[k]|=1ULL<<j;
      for(int i=0;i<3;i++)val[k][i]=X[i]*pts[k].x+Y[i]*pts[k].y+Z[i]*pts[k].z;
    }
    return rec(init);
 }
};
int dep=0;long long nodes=0;
void visit(I a,I b,I g,int sx,int sy,int e,int depth=0){
 nodes++;dep=max(dep,depth);
 if(depth>=8){Problem q;if(!q.possible(a,b,g,sx,sy,e))return;}
 I l[]={a,b,g};int i=depth%3;I p=l[i];N m=(p.l+p.h)/2;
 if(m==p.l||depth>=48){fprintf(stderr,"Unresolved box.\n");exit(1);}
 l[i]=I(p.l,m);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
 l[i]=I(m,p.h);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
}
void test(){
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)near[i][j]=dst(pts[i],pts[j])<=K*K;
 for(int sx:{1,-1})for(int sy:{1,-1})for(int e:{1,-1})
    visit({0,52*K/100},{0,K},{0,415*K/1000},sx,sy,e);
}
int main(){
 n=nmax;
 for(auto w:shifts)for(int i=0;i<7;i++)for(int j=0;j<i;j++){
   req[0]=w;req[1]=opts[i];req[2]=opts[j];
   test();
 }
 printf("satellite first pass: %lld boxes, %lld assignments, depth %d\n",nodes,nt,dep);fflush(stdout);
 req[2]=P(-500,500,500);
 for(auto w:shifts)for(auto edge:opts){
   req[0]=w;req[1]=edge;
   for(int t:{-700,-300})for(int a:{500,600})for(int b:{500,600}){
     if(a+b>1100)continue;
     pts[n-1]=P(t,a,b);
     test();
   }
 }
 printf("satellite: passed %lld boxes, %lld assignments, depth %d\n",nodes,nt,dep);
}
