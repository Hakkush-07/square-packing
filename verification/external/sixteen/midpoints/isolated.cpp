// Signed coordinates are in thousandths. See ../ownership.md.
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
 if(m==p.l||depth>=48){printf("%d %lld %lld %lld %d %d %d nodes%lld\n",depth,a.l,b.l,g.l,sx,sy,e,nodes);fprintf(stderr,"Unresolved box.\n");exit(1);}
 l[i]=I(p.l,m);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
 l[i]=I(m,p.h);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
}

int main(){
  int C[]={-1,-1,1};
  int rest[4][3]={{500,-500,0},{-500,500,0},{-500,0,-500},{0,-500,-500}};
  int cnt=0;
  constexpr int k=0; // The free edge at (--+) lies along the first axis.
  for(int f=0;f<6;f++) for(auto& extra:rest){
    // Signed face centre in direction l.
    int l=f%3,sgn=f<3?1:-1;
    if(f>=3 && ((l!=k&&C[l]==-1)||extra[l]==-500))continue;
    auto point=[&](int *v){return P(sgn*v[l]-500,v[(l+1)%3],v[(l+2)%3]);};
    int v[3];
    n=0;
    for(int j=0;j<3;j++)v[j]=(j==k?0:500*C[j]);
    given[0]=point(v);
    given[2]=point(extra);
    for(int d=0;d<3;d++){
      for(int j=0;j<3;j++)v[j]=(j==d?500:600)*C[j];
      if(d==k)given[1]=point(v);else pts[n++]=point(v);
      for(int e:{1,-1})if(d!=l||e!=sgn){
        for(int j=0;j<3;j++)v[j]=j==d?500*e:0;
        pts[n++]=point(v);
      }
    }
    v[0]=v[1]=v[2]=0;pts[n++]=point(v);
    // Seven probes at each of the seven assigned edges.
    for(int d=0;d<3;d++)for(int a:{1,-1})for(int b:{1,-1}){
      int r=(d+1)%3,t=(d+2)%3;
      v[d]=0;v[r]=500*a;v[t]=500*b;
      bool skip=(d==k&&a==C[r]&&b==C[t]);
      for(auto &p:rest)if(v[0]==p[0]&&v[1]==p[1]&&v[2]==p[2])skip=true;
      if(skip)continue;
      for(int u:{0,200,-200}){
        v[d]=u;
        pts[n++]=point(v);
        if(u)for(int j:{r,t}){
          v[j]=v[j]/5*6;
          pts[n++]=point(v);
          v[j]=v[j]/6*5;
        }
      }
    }
    // Seven points of the opposite corner patch.
    v[k]=-500*C[k];
    for(int p:{500,600,775})for(int q:{500,600,775}){
      if(p==775&&q!=500)continue;
      int r=(k+1)%3,t=(k+2)%3;
      v[r]=p*C[r];v[t]=q*C[t];
      pts[n++]=point(v);
    }
    if(n!=64)return 1;
    cnt++;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)near[i][j]=dst(pts[i],pts[j])<=K*K;
    for(int sx:{1,-1})for(int sy:{1,-1})for(int e:{1,-1})
      visit({0,52*K/100},{0,K},{0,415*K/1000},sx,sy,e);
  }
  printf("isolated: %d passes, %lld boxes, %lld assignments, depth %d\n",cnt,nodes,nt,dep);
}
