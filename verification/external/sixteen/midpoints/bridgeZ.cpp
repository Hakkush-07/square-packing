// A singleton midpoint on either horizontal face is impossible.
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
{0,0,-500},{0,-500,0},{100,0,-500},{100,-500,0},
{0,200,-500},{100,200,-500},{0,200,-600},
{0,-500,200},{100,-500,200},{0,-600,200},
{100,600,500},{100,600,-500},{100,-600,500},
{100,500,600},{100,500,-600},{100,-500,600},
{0,500,500},{0,500,-500},{0,-500,500},
{0,-250,300},{0,-250,-300},{50,-250,-300},{50,-250,100},{0,-175,0},
{0,0,0}};
constexpr int nmax=sizeof(pts)/sizeof(P);
int n,mode;
N dst(P x,P y){return (x.x-y.x)*(x.x-y.x)+(x.y-y.y)*(x.y-y.y)+(x.z-y.z)*(x.z-y.z);}
bool near[nmax][nmax];
struct Box{N l[3],h[3];unsigned long long high[3],low[3];};
long long nt=0;
static_assert(nmax<=64);
struct Problem{
 I X[3],Y[3],Z[3];
 I val[nmax][3];unsigned long long block[nmax];
 N d;
 bool rec(Box b){
  nt++;
  I x,y,z; for(int pass=0;pass<2;pass++){x=0;y=0;z=0;
  for(int i=0;i<3;i++){I v=5000000LL-I(b.l[i],b.h[i]);x=x+X[i]*v;y=y+Y[i]*v;z=z+Z[i]*v;}
    x.l=max(x.l,-H);x.h=min(x.h,d);
    y.l=max(y.l,max(-4600000LL,-H-x.h));y.h=min(y.h,min(4600000LL,H+x.h));
    z.l=max(z.l,max(-4600000LL,-H-x.h));z.h=min(z.h,min(4600000LL,H+x.h));
    if(mode!=2){
      x.l=max(x.l,-1000000LL);
      auto sq=[](N x){return x*x;};
      I& a=mode==0?y:z; I& b=mode==0?z:y;
      a.l=max(a.l,-1860000LL);b.l=max(b.l,-2160000LL);b.h=min(b.h,2160000LL);
      if(sq(mag(x).h)+sq(mag(a).h)<sq(2070000LL))return false;
      if(sq(mag(a).h)+sq(H-mag(b).l)<sq(3930000LL))return false;
      if(sq(mag(a-6000000LL).h)+sq(H-mag(b).l)<sq(4370000LL))return false;
    }
    if(x.l>x.h||y.l>y.h||z.l>z.h)return false;
  for(int i=0;i<3;i++){
    I q=X[i]*x+Y[i]*y+Z[i]*z;
    b.l[i]=max(b.l[i],H-q.h);b.h[i]=min(b.h[i],H-q.l);
    if(b.l[i]>b.h[i])return false;
    auto tighten=[&](I* A,I v){

      I rhs=v;
      for(int j=0;j<3;j++)if(j!=i)rhs=rhs-A[j]*(H-I(b.l[j],b.h[j]));
      if(mag(A[i]).l<100)return;
      if(A[i].l<0){rhs=-rhs;}
      I den=mag(A[i]);
      N l=(rhs.l*K)/(rhs.l>=0?den.h:den.l)-1,h=(rhs.h*K)/(rhs.h>=0?den.l:den.h)+1;
      b.l[i]=max(b.l[i],H-h);b.h[i]=min(b.h[i],H-l);
    };
    tighten(X,x);tighten(Y,y);tighten(Z,z);
    if(b.l[i]>b.h[i])return false;
  }
  }
  for(int i=0;i<3;i++)if(mag(X[i]).l>9000000LL){
   auto v=X[i].l>0?b.low[i]:b.high[i];
   if(v){
    auto test=[&](N py,N pz){
      I dy=py-y,dz=pz-z;
      for(int j=0;j<3;j++)if(i!=j){
       auto p=mag(Y[j]*dz-Z[j]*dy);
       if(p.h>mag(X[i]).l/2)return true;
      }
      return false;
    };
    for(auto bits=v;bits;bits&=bits-1){
      int k=__builtin_ctzll(bits); if(pts[k].x<0)continue;
      if(!test(pts[k].y,pts[k].z))return false;
      for(auto sub=bits&(bits-1);sub;sub&=sub-1){
       int j=__builtin_ctzll(sub);if(pts[j].x<0)continue;
       if(!test((pts[k].y+pts[j].y)/2,(pts[k].z+pts[j].z)/2))return false;
      }
    }
   }
  }

  int best=1000,kbest=-1,ms=0;
  for(int k=0;k<n;k++){
    bool ok=false;int mask=0;
    for(int i=0;i<3;i++){
      auto q=val[k][i];
      auto hworld=q-X[i]*x-Y[i]*y-Z[i]*z;
      if((b.high[i]>>k&1)||(b.low[i]>>k&1)){ok=true;break;}
      if(hworld.l<-H&&q.l<0&&b.l[i]+q.l<0&&(mode==1||(q-H*Y[i]).l<0)&&(mode==0||(q-H*Z[i]).l<0)&&!(block[k]&b.high[i]))mask|=1<<i;
      if(hworld.h>H&&q.h>0&&(mode==1||(q-H*Y[i]).h>0)&&(mode==0||(q-H*Z[i]).h>0)&&b.h[i]+q.h>K&&!(block[k]&b.low[i]))mask|=8<<i;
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
    d=min(H,(K-H*(mag(X[0])+mag(X[1])+mag(X[2]))).h);
    Box init{};
    for(int i=0;i<3;i++){
      init.h[i]=mode==1?K:K-Y[i].l/2;
      if(mode!=2){I t=X[i]*1000000LL+Y[i]*(mode?H:2000000LL)+Z[i]*(mode?2000000LL:H);
      init.l[i]=max(init.l[i],-t.h);init.h[i]=min(init.h[i],K-t.l);}
      if(mode!=0){I t=H*Z[i];init.l[i]=max(init.l[i],-t.h);init.h[i]=min(init.h[i],K-t.l);}
    }
    for(int i=0;i<3;i++)if(init.l[i]>init.h[i])return false;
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
 if(depth>=48||m==p.l){fprintf(stderr,"Unresolved box %d %d %d %lld %lld %lld.\n",sx,sy,e,a.l,b.l,g.l);exit(1);}
 l[i]=I(p.l,m);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
 l[i]=I(m,p.h);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
}
int main(){
 n=nmax;
 for(mode=0;mode<2;mode++){
  pts[n-1]=mode==0?P(0,0,500):P(0,500,0);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)near[i][j]=dst(pts[i],pts[j])<=K*K;
  for(int sx:{1,-1})for(int sy:{1,-1})for(int e:{1,-1}){
    visit({0,52*K/100},{0,K},{0,415*K/1000},sx,sy,e);
    printf("horizontal face mode %d signs %d %d %d cumulative %lld orientation nodes, %lld assignments, depth %d\n",mode,sx,sy,e,nodes,nt,dep);fflush(stdout);
  }
 }
}
