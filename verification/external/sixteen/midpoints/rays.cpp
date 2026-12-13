// Signed coordinates in thousandths. See ../ownership.md.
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
struct P{N x,y,z;constexpr P(N a=0,N b=0,N c=0):x(a*(K/1000)),y(b*(K/1000)),z(c*(K/1000)){}};
P pts[64]={{0,0,0}}, given[3]={{0,0,0}};
constexpr int nmax=64;
int n;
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
  x.l=max(x.l,-8661000LL);x.h=min(x.h,d);
  y.l=max(y.l,-8661000LL);
  if(x.h<x.l||y.h<y.l||z.h<z.l)return false;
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
      bool lower=true,upper=true;
      for(auto p:given){
        auto diff=X[i]*(pts[k].x-p.x)+Y[i]*(pts[k].y-p.y)+Z[i]*(pts[k].z-p.z);
        if(diff.l>=0)lower=false;
        if(diff.h<=0)upper=false;
      }
      if(lower&&hworld.l<-H&&q.l<0&&b.l[i]+q.l<0&&!(block[k]&b.high[i]))mask|=1<<i;
      if(upper&&hworld.h>H&&q.h>0&&b.h[i]+q.h>K&&!(block[k]&b.low[i]))mask|=8<<i;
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
    d=min(5000000LL,(K-5000000LL*(mag(X[0])+mag(X[1])+mag(X[2]))).h);
    Box init{};
    for(int i=0;i<3;i++){
      init.l[i]=0;init.h[i]=K;
      for(auto p:given){I w=X[i]*p.x+Y[i]*p.y+Z[i]*p.z;
      init.l[i]=max(init.l[i],-w.h);init.h[i]=min(init.h[i],K-w.l);}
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
 if(m==p.l){fprintf(stderr,"Unresolved box.\n");exit(1);}
 l[i]=I(p.l,m);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
 l[i]=I(m,p.h);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
}


int main(){
 int r[3]={500,500,0};
 int w[3]={600,600,500};
 int count=0;
 for(int f:{0,2,3,5})for(int t:{150,200})for(int d=0;d<3;d++)for(int a:{-500,500})for(int b:{-500,500}){
   int q[3];q[d]=0;q[(d+1)%3]=a;q[(d+2)%3]=b;
   if(a>0&&b>0)continue;
   if(f!=0&&t==150)continue;
   if(f%3==2&&q[0]>q[1])continue;
   int i=f%3,sign=f<3?1:-1;
   auto point=[&](int *v){return P(sign*v[i]-500,v[(i+1)%3],v[(i+2)%3]);};
   n=0;
   auto ban=[&](int x,int y,int z){
     int p[3]={x,y,z};P h=point(p);
     for(int j=0;j<n;j++)if(dst(pts[j],h)==0)return;
     if(n>=64)exit(11);
     pts[n++]=h;
   };
   given[0]=point(r);given[1]=point(w);given[2]=point(q);
   for(int j=0;j<3;j++)for(int s:{1,-1})if(j!=i||s!=sign)ban(j?0:500*s,j==1?500*s:0,j==2?500*s:0);
   ban(500,600,600);ban(600,500,600);
   for(int u:{-200,0,200})for(int v:{0,100}){
     ban(500+v,u,500);ban(500,u,500+v);ban(u,500+v,500);ban(u,500,500+v);
   }
   for(int x:{500,600,775})for(int y:{500,600,775})ban(x,y,-500);
   ban(500,600,-600);ban(600,500,-600);
   if(f==0){ban(600,t,500);ban(600,t,-500);}
   count++;
   for(int j=0;j<n;j++)for(int k=0;k<n;k++)near[j][k]=dst(pts[j],pts[k])<=K*K;
   for(int sx:{1,-1})for(int sy:{1,-1})for(int e:{1,-1})
     visit({0,52*K/100},{0,K},{0,415*K/1000},sx,sy,e);
 }
 printf("rays: %d passes, %lld boxes, %lld assignments, depth %d\n",count,nodes,nt,dep);
}
