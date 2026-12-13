// Five forced points for the tile containing two face centres.
// See ../ownership.md. Compile as C++17.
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
P pts[]={
{500,500,0},{500,0,500},{500,0,-500},{0,500,500},{0,500,-500},
{0,0,500},{0,0,-500},{-500,0,0},{0,-500,0},
{500,500,200},{500,500,-200},{500,200,500},{500,200,-500},{500,-200,500},{500,-200,-500},
{600,200,500},{600,-200,500},{600,200,-500},{600,-200,-500},{200,500,500},{-500,500,0},{-500,-500,0},{0,0,0}};
P pres[]={{500,0,0},{0,500,0},{500,-500,0}};
P targets[]={{250,-300,500},{250,300,500},{250,300,550},{250,-100,550},{175,0,500}};
constexpr int nmax=sizeof(pts)/sizeof(P);
int n;
N dst(P x,P y){return (x.x-y.x)*(x.x-y.x)+(x.y-y.y)*(x.y-y.y)+(x.z-y.z)*(x.z-y.z);}
bool near[nmax][nmax];
struct Box{N l[3],h[3];unsigned long long high[3],low[3];};
long long nt=0;
static_assert(nmax<=64);

struct Problem{
 I X[3],Y[3],Z[3];
 I val[nmax][3];unsigned long long block[nmax];
 N d,dy,dz;
 bool rec(Box b){
  nt++;
  I x(0), y(0), z(0);
  for(int i=0;i<3;i++){
    I v=H-I(b.l[i],b.h[i]);
    x=x+X[i]*v;y=y+Y[i]*v;z=z+Z[i]*v;
  }
  if(mag(x).l>d+H||mag(y).l>dy+H||mag(z).l>dz+H)return false;

  for(int k=1;k<=5;k++){ N a=mag(x-pts[k].x).h,b=mag(y-pts[k].y).h; if(a*a+b*b<=2070000LL*2070000LL&&mag(z).h<=H)return false;} for(int k=0;k<9;k++){
    N a=mag(x-pts[k].x).h,u=mag(y-pts[k].y).h,c=mag(z-pts[k].z).h;
    if(a*a+u*u+c*c<=H*H)return false;
  }

  for(int i=0;i<3;i++)if((b.high[i]|b.low[i])&1){
    int sig=0;
    for(int j=0;j<3;j++)if(i!=j){
      int s=(b.high[j]&96)?1:(b.low[j]&96)?-1:0;
      if(!s)continue;
      I t=signum(s,X[j]-Y[j]);
      if(t.l>=0)sig++;
      if(t.h<=0)sig--;
    }
    if(sig==2)return false;
  }
  int best=1000,kbest=-1,ms=0;
  for(int k=0;k<n;k++){
    bool ok=false;int mask=0;
    for(int i=0;i<3;i++){
      auto q=val[k][i];
      auto hworld=q-X[i]*x-Y[i]*y-Z[i]*z;
      if((b.high[i]>>k&1)||(b.low[i]>>k&1)){ok=true;break;}
      bool neg=true,pos=true;
      for(P p:pres){
       I t=X[i]*(pts[k].x-p.x)+Y[i]*(pts[k].y-p.y)+Z[i]*(pts[k].z-p.z);
       if(t.l>=0)neg=false;
       if(t.h<=0)pos=false;
      }
      if(neg&&hworld.l<-H&&b.l[i]+q.l<0&&!(block[k]&b.high[i]))mask|=1<<i;
      if(pos&&hworld.h>H&&b.h[i]+q.h>K&&!(block[k]&b.low[i]))mask|=8<<i;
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
    I W[3];int j=0; for(auto r:{X,Y,Z}) W[j++]=K-H*(mag(r[0])+mag(r[1])+mag(r[2]));
    d=W[0].h;dy=W[1].h;dz=W[2].h;
    Box init{};
    for(int i=0;i<3;i++){
      init.l[i]=-3*K;init.h[i]=3*K;
      for(P p:pres){
       I t=X[i]*p.x+Y[i]*p.y+Z[i]*p.z;
       init.l[i]=max(init.l[i],-t.h);init.h[i]=min(init.h[i],K-t.l);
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
 if(m==p.l||depth>=48){fprintf(stderr,"Unresolved box %d %d %d %lld %lld %lld.\n",sx,sy,e,a.l,b.l,g.l);exit(1);}
 l[i]=I(p.l,m);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
 l[i]=I(m,p.h);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
}
int main(){
 n=nmax;
 for(P p:targets){
  pts[n-1]=p;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)near[i][j]=dst(pts[i],pts[j])<=K*K;
  for(int sx:{1,-1})for(int sy:{1,-1})for(int e:{1,-1})
   visit({0,52*K/100},{0,K},{0,415*K/1000},sx,sy,e);
  printf("tile T cumulative %lld orientation nodes, %lld assignments, depth %d\n",nodes,nt,dep);fflush(stdout);
 }
}
