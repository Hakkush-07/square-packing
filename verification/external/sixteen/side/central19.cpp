#include <algorithm>
// Central orientation test. All distances are in thousandths.
// Quaternion (1, m*t), ||t||_infinity=1. Integer intervals scaled by K.
#include <cassert>
#include <iostream>
#include <vector>

#include <cstdint>
using namespace std;
using I=long long;
using U=uint64_t;
constexpr I K=65536;
struct T{I l,h; T(I x=0):l(x),h(x){} T(I x,I y):l(x),h(y){} };
T operator+(T x,T y){return {x.l+y.l,x.h+y.h};}
T operator-(T x,T y){return {x.l-y.h,x.h-y.l};}
T operator-(T x){return {-x.h,-x.l};}
T operator*(T x,T y){return {min({x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h}),max({x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h})};}
struct P{int x[3]; P(int a=0,int b=0,int c=0):x{a,b,c}{} int&operator[](int i){return x[i];}};
P operator-(P a,P b){for(int i=0;i<3;i++){a[i]-=b[i];}return a;}
P operator*(int s,P b){for(int i=0;i<3;i++){b[i]*=s;}return b;}
vector<P> must{{},{500,0,0},{0,500,0},{0,0,500}},omit;
struct Q{T r,w;};
Q dot(P x,Q y[]){
 T r=0,w=0;for(int i=0;i<3;i++){r=r+x[i]*y[i].r;w=w+x[i]*y[i].w;}return {r,w};
}
struct B{U ok[6];};U samebad[64];
long long nodes=0,rec=0;int depth=0;
struct Test{
 T m,d; Q a[3][3]; // a[i] is column i
 U incompatible[6][64]; bool ready[6][64];
 bool poss(int i,P p,int k=0){
  Q v=dot(p,a[i]); // (p[i]-k)+m(v.r + m*(v.w-k*d)) > 0
  // v.r has scale K,v.w K^2,d K^2, m K
  T l1=v.r;
  T l2=v.w-k*d;
  // Compare strictly with zero. For zero constant term divide by m>0.
  if (p[i]==k&&l1.h==0)return l2.h>0;
  T h=l1*(K*K)+m*l2;
  if(p[i]==k)return h.h>0;
  return (__int128)(p[i]-k)*K*K*K*K+(__int128)h.h*(h.h>0?m.h:m.l)>0;
 }
 // For a chosen violation, which points cannot violate the opposite face?
 U bad(int j,int p){
  if(ready[j][p])return incompatible[j][p];
  U res=0;
  for(int k=0;k<(int)omit.size();k++)
   if(!poss(j%3,(j<3?1:-1)*(omit[p]-omit[k]),1000))res|=1ULL<<k;
  ready[j][p]=true;return incompatible[j][p]=res;
 }
 // Select an unassigned point with fewest remaining choices and branch.
 bool go(B b,U remain){
  rec++;
  while(remain){
   int z=7,id=-1,ms=0;
   for(U x=remain;x;x&=x-1){
    int u=__builtin_ctzll(x);
    int w=0;for(int j=0;j<6;j++)w|=int((b.ok[j]>>u)&1)<<j;
    int cnt=__builtin_popcount(w);
    if(!cnt)return false;if(cnt<z){z=cnt;id=u;ms=w;}
   }
   remain^=1ULL<<id;
   if(z==1){
    int j=__builtin_ctz(ms); b.ok[(j+3)%6]&=~bad(j,id);b.ok[j]&=~samebad[id];
   }else{
    for(;ms;ms&=ms-1){
     int j=__builtin_ctz(ms); B c=b;c.ok[(j+3)%6]&=~bad(j,id);c.ok[j]&=~samebad[id];if(go(c,remain))return true;
    }return false;
   }
  }
  return true;
 }
 bool feasible(T w,T x,T y,T z){
  m=w;T t[]={x,y,z};d=x*x+y*y+z*z;
  if((w*(T(x.l>0?x.l:x.h<0?-x.h:0)+T(y.l>0?y.l:y.h<0?-y.h:0)+T(z.l>0?z.l:z.h<0?-z.h:0))).l>K*K)return false;
  for(int i=0;i<3;i++){
   int j=(i+1)%3,k=(i+2)%3;
   a[i][i]={0,t[i]*t[i]-t[j]*t[j]-t[k]*t[k]};
   a[i][j]={2*t[k],2*t[i]*t[j]};
   a[i][k]={-2*t[j],2*t[i]*t[k]};
  }
  for(P q:must)for(P p:must)for(int j=0;j<3;j++) if(!poss(j,p-q,-1000))return false;
  B b{};int n=omit.size();
  for(int i=0;i<n;i++){
   bool ok=false;
   for(int j=0;j<6;j++){
    bool av=true;
    for(P q:must)if(!poss(j%3,(j<3?1:-1)*(omit[i]-q))){av=false;break;}
    if(av){b.ok[j]|=1ULL<<i;ready[j][i]=false;ok=true;}
   }
   if(!ok)return false;
  }
  return go(b,~U(0)>>(64-n));
 }
};
constexpr int maxdep=39;
bool visit(T m,T u,T v,int i,int s,int dep=0){
 nodes++;depth=max(depth,dep); T t[3];t[i]=s*K;t[(i+1)%3]=u;t[(i+2)%3]=v;
 Test a;
 if(!a.feasible(m,t[0],t[1],t[2]))return true;
 if(dep>=maxdep){cerr<<"Unresolved idx="<<i<<" s="<<s<<" m,u,v="<<m.l<<","<<u.l<<","<<v.l<<" nodes="<<nodes<<" rec="<<rec<<"\n";return false;}
 T ps[]={m,u,v};int k=dep%3;T &r=ps[k];I h=r.h,l=r.l,j=l+(h-l)/2;
 assert(j!=l);
 r.h=j;if(!visit(ps[0],ps[1],ps[2],i,s,dep+1))return false;
 r.h=h;r.l=j;return visit(ps[0],ps[1],ps[2],i,s,dep+1);
}


int main(){
 must={{0,0,0},{-500,0,0},{0,500,0},{0,0,-500}};
 vector<P> tests={{50,350,500},{150,250,500},{-150,350,490},{-50,250,490},{-50,350,490},{50,150,490},{50,250,490},{50,350,490},{150,50,490},{150,150,490},{150,250,490}};
 for (P test:tests){
  omit={{500,0,0},{0,-500,0},{0,0,500},{0,-500,-500},{-500,0,-500},{-500,-500,0},{500,0,-500},{500,-500,0},{0,500,-500},{-500,500,0},{500,500,0},{0,-500,500},{-500,0,500},{500,0,500},{0,500,500},{-500,-200,-500},{-500,200,-500},{500,-200,-500},{500,200,-500},{500,-500,-200},{500,-500,200},{-200,500,-500},{200,500,-500},{-500,500,-200},{-500,500,200},{-500,-200,500},{-500,200,500},{-200,500,500},{200,500,500},{-500,-500,200},{0,-500,-250},{0,-500,-400},{0,-500,-100},{0,-250,500},{0,-400,500},{0,-100,500},{500,250,0},{500,400,0},{500,100,0},{500,0,250},{500,0,400},{500,0,100},{500,250,250},{-500,-500,-500},{500,500,-500},{500,-500,500},{500,500,500}};
  omit.push_back(test);
  fill(begin(samebad),end(samebad),0ULL);nodes=rec=depth=0;
  assert(omit.size()<=64);
  for(int a=0;a<(int)omit.size();a++)for(int b=0;b<(int)omit.size();b++)for(P p:must){
   P q=omit[a]-2*p-(-1)*omit[b];if(!q[0]&&!q[1]&&!q[2])samebad[a]|=1ULL<<b;
  }
  for(int i=0;i<3;i++)for(int s:{1,-1})if(!visit({0,27200},{-K,K},{-K,K},i,s))return 1;
  cout<<"point "<<test[0]<<" "<<test[1]<<" "<<test[2]<<" boxes="<<nodes<<" searches="<<rec<<" depth="<<depth<<endl;
 }
}
