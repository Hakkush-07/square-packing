// Asymmetric corner patch used in the grouped cross-edge argument.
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
 {-300,0,500},{-300,0,600},{-300,100,500},
 {0,-300,500},{0,-300,600},{100,-300,500},
 {0,100,-200},{505,0,520},{0,505,520},
};
constexpr int nmax=sizeof(pts)/sizeof(P);
int n;
N dst(P x,P y){return (x.x-y.x)*(x.x-y.x)+(x.y-y.y)*(x.y-y.y)+(x.z-y.z)*(x.z-y.z);}
bool near[nmax][nmax];
struct Box{N l[3],h[3];unsigned long long high[3],low[3];};
long long nt=0;
static_assert(nmax<=64);
int test;
int depthT;struct Problem{
 I X[3],Y[3],Z[3];
 I val[nmax][3];unsigned long long block[nmax];
 N d,d2,d3,zlo,zhi;
 bool rec(Box b){
  ++nt;
  I x,y,z; for(int pass=0;pass<2;pass++){x=0;y=0;z=0;
  for(int i=0;i<3;i++){I v=5000000LL-I(b.l[i],b.h[i]);x=x+X[i]*v;y=y+Y[i]*v;z=z+Z[i]*v;}
  z.l=max(z.l,zlo);z.h=min(z.h,zhi); x.h=min(x.h,d);y.h=min(y.h,d2);z.h=min(z.h,min(8661000LL,d3+H));
  z.h=min(z.h,H);z.l=max(z.l,1000000LL);
  x.l=max(x.l,-1300000LL);y.l=max(y.l,-1300000LL);
  if(x.l>x.h||y.l>y.h||z.l>z.h)return false;
  auto sq=[](N v){return v*v;};
  auto hit=[&](I u,I v,I w,bool ok1,bool ok2,bool ok3){
   if(sq(mag(u).h)+sq(mag(v).h)+sq(mag(w).h)<=sq(H))return true;
   if(ok1 && sq(mag(v).h)+sq(mag(w).h)<=sq(3930000LL))return true;
   if(ok2 && sq(mag(u).h)+sq(mag(w).h)<=sq(3930000LL))return true;
   if(ok3 && sq(mag(u).h)+sq(mag(v).h)<=sq(3930000LL))return true;
   if(ok1&&ok2&&(ok3||mag(w).h<=3000000LL))return true;
   if(ok2&&ok3&&mag(u).h<=3000000LL)return true;
   if(ok1&&ok3&&mag(v).h<=3000000LL)return true;
   return false;
  };
  N dy=(K-H*(mag(Y[0])+mag(Y[1])+mag(Y[2]))).l;
  N dx=(K-H*(mag(X[0])+mag(X[1])+mag(X[2]))).l;
  N dz=(K-H*(mag(Z[0])+mag(Z[1])+mag(Z[2]))).l;
  for(auto p:pts){
    I u=x-p.x,v=y-p.y,w=z-p.z;
    if(hit(u,v,w,!p.x||mag(u).h<=dx,!p.y||mag(v).h<=dy,mag(w).h<=dz))return false;
  }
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

  for(int i=0;i<3;i++)if(mag(Y[i]).l>9000000LL){
   auto v=Y[i].l>0?b.low[i]:b.high[i];
   if(v){
    auto test=[&](N px,N pz){
      I dx=px-x,dz=pz-z;
      for(int j=0;j<3;j++)if(i!=j){
       auto p=mag(X[j]*dz-Z[j]*dx);
       if(p.h>mag(Y[i]).l/2)return true;
      }
      return false;
    };
    for(auto bits=v;bits;bits&=bits-1){
      int k=__builtin_ctzll(bits); if(pts[k].y<0)continue;
      if(!test(pts[k].x,pts[k].z))return false;
      for(auto sub=bits&(bits-1);sub;sub&=sub-1){
       int j=__builtin_ctzll(sub);if(pts[j].y<0)continue;
       if(!test((pts[k].x+pts[j].x)/2,(pts[k].z+pts[j].z)/2))return false;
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
      if(hworld.h>H&&q.h>0&&b.h[i]+q.h>K&&!(block[k]&b.low[i]))mask|=8<<i;
    }
    if(ok)continue;
    if(!mask)return false;
    int count=__builtin_popcount(mask);
    if(count<best){best=count;kbest=k;ms=mask;}
  }
  if(kbest<0){if(depthT>=48)cout<<x.l<<" "<<x.h<<" "<<y.l<<" "<<y.h<<" "<<z.l<<" "<<z.h<<endl;return true;}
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
    d=min(5000000LL,(K-5000000LL*(mag(X[0])+mag(X[1])+mag(X[2]))).h);
    d2=min(H,(K-H*(mag(Y[0])+mag(Y[1])+mag(Y[2]))).h);
    d3=min(H,(K-H*(mag(Z[0])+mag(Z[1])+mag(Z[2]))).h);
    Box init{};
    for(int i=0;i<3;i++){
      I w=X[i]*1000000LL+Y[i]*1000000LL+Z[i]*5000000LL;
      I f=X[i]*1000000LL+Z[i]*6000000LL,g=Y[i]*1000000LL+Z[i]*6000000LL;
      I h=6200000LL*Z[i];
      init.l[i]=max({0LL,-w.h,-f.h,-g.h,-h.h});init.h[i]=min({K,K-w.l,K-f.l,K-g.l,K-h.l});
      if(init.l[i]>init.h[i])return false;
    }
    for(int k=0;k<n;k++){
      block[k]=0;
      for(int j=0;j<n;j++)if(near[k][j])block[k]|=1ULL<<j;
      for(int i=0;i<3;i++)val[k][i]=X[i]*pts[k].x+Y[i]*pts[k].y+Z[i]*pts[k].z;
    }
    zlo=1000000LL;zhi=H;return rec(init);
 }
};
int dep=0;long long nodes=0;
void visit(I a,I b,I g,int sx,int sy,int e,int depth=0){
 depthT=depth;nodes++;dep=max(dep,depth);
 if(depth>=8){Problem q;if(!q.possible(a,b,g,sx,sy,e))return;}
 I l[]={a,b,g};int i=depth%3;I p=l[i];N m=(p.l+p.h)/2;
 if(m==p.l||depth>=48){printf("test%d %d %lld %lld %lld %d %d %d nodes%lld\n",test,depth,a.l,b.l,g.l,sx,sy,e,nodes);fprintf(stderr,"Unresolved box.\n");exit(1);}
 l[i]=I(p.l,m);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
 l[i]=I(m,p.h);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
}
int main(){
 n=nmax;
 P g[]={{505,0,500},{505,0,520},{100,0,640},{100,0,640},{0,0,620}};
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(test=0;test<2;test++){
   pts[7]=g[i];pts[8]=g[j];swap(pts[8].x,pts[8].y);cout<<i<<" "<<j<<" ";
   pts[6]=P(0,test?0:100,-200);cout<<"test "<<test<<endl;
   nodes=nt=dep=0;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)near[i][j]=dst(pts[i],pts[j])<=K*K;
  for(int sx:{1,-1})for(int sy:{1,-1})for(int e:{1,-1})visit({0,52*K/100},{0,K},{0,415*K/1000},sx,sy,e);
  printf("case %d: %lld boxes, %lld assignments, depth %d\n",test,nodes,nt,dep);fflush(stdout);
 }
}
