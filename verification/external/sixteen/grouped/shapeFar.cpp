// Fixed probes on a face. Exact interval checks. Compile as C++17.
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

P probes[]={{0,0,500},{0,0,-500},{0,-500,0},{0,600,0},{160,0,-500},{100,600,500},{-500,500,0},{-500,-500,0},{-500,0,500},{-500,0,-500}};
constexpr int nmax=sizeof(probes)/sizeof(P);
int n;
P *pts;

N dst(P x,P y){return (x.x-y.x)*(x.x-y.x)+(x.y-y.y)*(x.y-y.y)+(x.z-y.z)*(x.z-y.z);}
bool near[nmax][nmax];
struct Box{N l[3],h[3];unsigned long long high[3],low[3];};
long long nt=0;
static_assert(nmax<=64);
bool debug=false;struct Problem{
 I X[3],Y[3],Z[3];
 I val[nmax][3];unsigned long long block[nmax];
 N d;
 bool rec(Box b){
  nt++;
  I x,y,z; for(int pass=0;pass<2;pass++){x=0;y=0;z=0;
  for(int i=0;i<3;i++){I v=5000000LL-I(b.l[i],b.h[i]);x=x+X[i]*v;y=y+Y[i]*v;z=z+Z[i]*v;}

    x.l=max(x.l,-1000000LL);x.h=min(x.h,d);
    y.l=max(y.l,-3661000LL);y.h=min(y.h,3700000LL);
    z.l=max(z.l,-3661000LL);z.h=min(z.h,3700000LL);
    if(x.l>x.h||y.l>y.h||z.l>z.h)return false;
    if(y.l>=3700000LL&&mag(z).l>=3000000LL)return false;
    if(mag(y-6000000LL).h*mag(y-6000000LL).h+mag(z).h*mag(z).h<3930000LL*3930000LL)return false;
    if(mag(y).l>x.h+H||mag(z).l>x.h+H)return false;
    if(mag(x).h*mag(x).h+mag(y).h*mag(y).h<2070000LL*2070000LL)return false;
    if(mag(y).h*mag(y).h+(H-mag(z).l)*(H-mag(z).l)<3930000LL*3930000LL)return false;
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
      if(hworld.l<-H&&q.l<0&&b.l[i]+q.l<0&&!(block[k]&b.high[i]))mask|=1<<i;
      if(hworld.h>H&&(q-H*Y[i]).h>0&&b.h[i]+q.h>K&&!(block[k]&b.low[i]))mask|=8<<i;
    }
    if(ok)continue;
    if(!mask)return false;
    int count=__builtin_popcount(mask);
    if(count<best){best=count;kbest=k;ms=mask;}
  }
  if(kbest<0){
    int codes[nmax];I x1[nmax],y1[nmax],z1[nmax];
    for(int k=0;k<n;k++)for(int i=0;i<3;i++){
      if((b.high[i]>>k&1)||(b.low[i]>>k&1)){
       int s=(b.high[i]>>k&1)?1:-1;
       codes[k]=s*(i+1);
       x1[k]=signum(s,X[i]);y1[k]=signum(s,Y[i]);z1[k]=signum(s,Z[i]);
      }
    }
    bool good=codes[0]!=codes[1]&&codes[0]!=codes[2]&&codes[1]!=codes[2]&&codes[2]==-codes[3]
       &&x1[0].h<500000&&x1[1].h<500000&&mag(x1[2]).h<2000000
       &&mag(z1[2]).h<4000000&&z1[1].h<500000&&y1[2].h<-8500000;
    if(!good&&debug){
      for(int j=0;j<n;j++)cout<<codes[j]<<" ";cout<<endl;
      for(int i=0;i<3;i++)cout<<x1[i].l<<" "<<y1[i].l<<" "<<z1[i].l<<" "<<b.l[i]<<" "<<b.h[i]<<endl;
    }
    return !good;
  }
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
      I v=X[i]*1000000LL+Z[i]*H;
      init.h[i]=min(K-Y[i].l/2,K-v.l);init.l[i]=max(0LL,-v.h);if(init.h[i]<init.l[i])return false;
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
 debug=depth>=46; if(depth>=8){Problem q;if(!q.possible(a,b,g,sx,sy,e))return;}
 I l[]={a,b,g};int i=depth%3;I p=l[i];N m=(p.l+p.h)/2;
 if(m==p.l||debug){fprintf(stderr,"Unresolved box.\n");exit(1);}
 l[i]=I(p.l,m);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
 l[i]=I(m,p.h);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
}

int main(){
 for(P q : {P(100,600,500),P(0,600,600),P(100,500,600)}){
   probes[5]=q;
   nodes=nt=dep=0;
   n=nmax;pts=probes;
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)near[i][j]=dst(pts[i],pts[j])<=K*K;
   for(int sx:{1,-1})for(int sy:{1,-1})for(int e:{1,-1})
     visit({0,52*K/100},{0,K},{0,415*K/1000},sx,sy,e);
   printf("shape: passed %lld boxes, %lld assignments, depth %d\n",nodes,nt,dep); fflush(stdout);
 }
}
