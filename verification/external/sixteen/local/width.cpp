// Strict point exclusions for a tile with three prescribed points.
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
P pts[64]={{0,0,0}}, given[2]={{0,0,0}};
constexpr int nmax=64;
int n;
N dst(P x,P y){return (x.x-y.x)*(x.x-y.x)+(x.y-y.y)*(x.y-y.y)+(x.z-y.z)*(x.z-y.z);}
bool near[nmax][nmax];
struct Box{N l[3],h[3];unsigned long long high[3],low[3];};
long long nt=0;
static_assert(nmax<=64);

struct Plane {
 N a=0,b=0,c=0,d=0;
 bool has=false;
 bool check(I p,I q){
   if(!has)return true;
   if((a*p+b*q).h<=0||(c*p+d*q).h<=0)return false;
   return true;
 }
 bool add(N y,N z) {
   if(y==0&&z==0)return false;
   if(!has){a=c=y;b=d=z;has=true;return true;}
   if(a*z-b*y==0&&a*y+b*z<0)return false;
   if(c*z-d*y==0&&c*y+d*z<0)return false;
   if(a*z-b*y<0) {
      if(y*d-z*c<0)return false;
      a=y;b=z;
   }
   if(c*z-d*y>0) {
      if(a*z-b*y<0)return false;
      c=y;d=z;
   }
   return true;
 }
};
struct Problem{
 I X[3],Y[3],Z[3];
 I val[nmax][3];unsigned long long block[nmax];
 N d;long long limit;
 bool rec(Box b){
  if(nt++>limit)return true;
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

  Plane W[3];bool contract=true;
  for(int i=0;i<3;i++){
    Plane& w=W[i];
    auto edge=[&](P p,P q,N t=0){
      N u[]={p.x-q.x,p.y-q.y,p.z-q.z};
      if(u[i]>t)return true;
      return w.add(u[(i+1)%3],u[(i+2)%3]);
    };
    I n[]={X[i],Y[i],Z[i]}; if(n[i].l<0){contract=false;continue;} if(n[i].l<K/2)contract=false;
    for(auto p=b.high[i];p;p&=p-1){
      auto r=pts[__builtin_ctzll(p)];
      if(!edge(r,P()))return false;
      for(auto z:given)if(!edge(r,z))return false;
      for(auto l=b.low[i];l;l&=l-1)if(!edge(r,pts[__builtin_ctzll(l)],K))return false;
    }
    for(auto p=b.low[i];p;p&=p-1){
      auto r=pts[__builtin_ctzll(p)];
      if(!edge(P(),r))return false;
      for(auto z:given)if(!edge(z,r))return false;
    }
    if(!w.check(n[(i+1)%3],n[(i+2)%3]))return false;
  }
  if(contract&&(W[0].has||W[1].has||W[2].has)){
    I n[3][3];
    for(int i=0;i<3;i++){
      n[i][0]=X[i];n[i][1]=Y[i];n[i][2]=Z[i];
    }
    I V[3][3];
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
      V[i][j]=I(n[i][j].l<0?-K:0,n[i][j].h>0?K:0);
    }
    for(int pass=0;pass<4;pass++){
      N larg=0;bool any=false;
      for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
        int k=3-i-j;
        I& e=V[i][j];I l=V[i][k];
        auto pos=[&](N a,N b){
          if((i+1)%3!=j)swap(a,b);
          if(!a)return;
          N val=(b>=0?l.h:l.l)*b;
          if(a>0)e.l=max(e.l,-val/a-1);else e.h=min(e.h,-val/a+1);
        };
        auto w=W[i];if(w.has){
          pos(w.a,w.b);pos(w.c,w.d);if(e.h<e.l)return false;
        }

        auto checkW=[&](P p,P q){
          N u[]={p.x-q.x,p.y-q.y,p.z-q.z};
          if(u[i]!=K||!u[j])return;
          I rhs=(n[i][j]*V[i][j]+n[i][k]*V[i][k]);
          N upper=rhs.h*K/(K+n[i][i].l)+1;
          N v=K*upper-u[k]*(u[k]>0?l.l:l.h);
          if(u[j]>0)e.h=min(e.h,v/u[j]+1);else e.l=max(e.l,v/u[j]-1);
        };
        for(auto p:given){checkW(p,P());checkW(P(),p);
             for(auto q:given)checkW(p,q);if(e.h<e.l)return false;}
        I rhs=-(V[j][i]*n[i][i]+V[i][k]*n[j][k]);
        e.l=max(e.l,rhs.l*K/(rhs.l<0?n[j][j].l:n[j][j].h)-1);
        e.h=min(e.h,rhs.h*K/(rhs.h>0?n[j][j].l:n[j][j].h)+1);
        if(e.h<e.l)return false;
        larg=max(larg,mag(e).h);
        if(e.l>-K || e.h<K)any=true;
      }
      if(larg<K)return false;
      if(!any)break;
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
    auto square=[](I v){return mag(v)*mag(v);};
    a=signum(sx,a);b=signum(sy,b);g=signum(e,g);
    if(mag(a).l+mag(b).l+mag(g).l>K)return false;
    I aa=square(a),bb=square(b),gg=square(g),ab=a*b,bg=b*g,ag=a*g;
    I denom=K+aa+bb+gg;
    I factor=I(2*K*K/denom.h,2*K*K/denom.l+1);
    X[0]=K-factor*(bb+gg); X[1]=factor*(ab-g); X[2]=factor*(ag+b);
    Y[0]=factor*(ab+g); Y[1]=K-factor*(aa+gg); Y[2]=factor*(bg-a);
    Z[0]=factor*(ag-b); Z[1]=factor*(bg+a); Z[2]=K-factor*(aa+bb);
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
    limit=nt+1500;return rec(init);
 }
};

int dep=0;long long nodes=0;
int maxd;
bool visit(I a,I b,I g,int sx,int sy,int e,int depth=0){
 nodes++;dep=max(dep,depth);
 if(depth>=7){Problem q;if(!q.possible(a,b,g,sx,sy,e))return true;}
 if(depth>=maxd || nodes>50000)return false;
 I l[]={a,b,g};int i=depth%3;I p=l[i];N m=(p.l+p.h)/2;
 if(m==p.l)return false;
 l[i]=I(p.l,m);if(!visit(l[0],l[1],l[2],sx,sy,e,depth+1))return false;
 l[i]=I(m,p.h);return visit(l[0],l[1],l[2],sx,sy,e,depth+1);
}
bool solve(){
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)near[i][j]=dst(pts[i],pts[j])<=K*K;
 for(int sx:{1,-1})for(int sy:{1,-1})for(int e:{1,-1})
   if(!visit({0,415*K/1000},{0,415*K/1000},{0,415*K/1000},sx,sy,e))return false;
 return true;
}
P getp(){int x,y,z;cin>>x>>y>>z;return P(x-500,y,z);}
int main(){
 while(cin>>maxd>>n){
    for(P &p:given)p=getp();
    if(n<1||n>64)abort();
    for(int i=0;i<n;i++)pts[i]=getp();
    nodes=nt=dep=0;
    bool ok=solve();
    cout<<ok<<" "<<nodes<<" "<<nt<<" "<<dep<<endl;
 }
}
