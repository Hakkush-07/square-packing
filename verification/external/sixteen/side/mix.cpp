// Neighbouring single face owner. See ../common-face.md.
// Coordinates relative to (.5,0,0) given in thousandths. Integer intervals at scale 10^7.
// Uses the same violation tests as the previous 17-cube verifier, with quaternion boxes.
#include <vector>
#include <cstdlib>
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
I signum(int s,I x){return s==1?x:-x;}
struct P{N x,y,z;constexpr P(N a=0,N b=0,N c=0):x(a*(K/1000)),y(b*(K/1000)),z(c*(K/1000)){}};
P list0[64]; P prescribed[12]; int cnt;
constexpr int nmax=64;
const P *pts;
int n;
N dst(P x,P y){return (x.x-y.x)*(x.x-y.x)+(x.y-y.y)*(x.y-y.y)+(x.z-y.z)*(x.z-y.z);}
bool near[nmax][nmax];
struct Box{N l[3],h[3];unsigned long long high[3],low[3];};
int current;long long nt=0;
static_assert(nmax<=64);
int mode;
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
 I val[nmax][3];int allow[nmax];unsigned long long block[nmax];
 N d; long long maxnt;
 bool rec(Box b){
  if(nt++>maxnt)return true;
  I x,y,z; for(int pass=0;pass<1;pass++){x=0;y=0;z=0;
  for(int i=0;i<3;i++){I v=5000000LL-I(b.l[i],b.h[i]);x=x+X[i]*v;y=y+Y[i]*v;z=z+Z[i]*v;}
  if((mode<3||mode==5)){
  x.l=max(x.l,-1000000LL);x.h=min(x.h,d);
  y.l=max(y.l,-1860000LL);y.h=min(y.h,4600000LL);
  z.l=max(z.l,-2160000LL);z.h=min(z.h,2160000LL);
  if(x.l>x.h||y.l>y.h||z.l>z.h)return false;
  auto sq=[](N p){return p*p;};

  if(sq(mag(x).h)+sq(mag(y).h)<sq(2070000LL))return false;
  if(sq(mag(y).h)+sq(H-mag(z).l)<sq(3930000LL))return false;
  if(sq(mag(y-6000000LL).h)+sq(H-mag(z).l)<sq(4370000LL))return false;
  }else{
  x.l=max({x.l,-H,mag(y).l-H,mag(z).l-H}); x.h=min(x.h,d);
  y.l=max(y.l,-H-x.h); y.h=min(y.h,H+x.h);
  z.l=max(z.l,-H-x.h); z.h=min(z.h,H+x.h);
  if(x.l>x.h||y.l>y.h||z.l>z.h)return false;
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
  if(current>12)for(int i=0;i<3;i++)if(mag(X[i]).l>9000000LL){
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

  if(current>=15){
  std::vector<P> given(prescribed,prescribed+cnt);
  given.push_back(P(0,500,0));
  if(mode==3||mode==4)given.push_back(P(0,0,500));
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
  }
  int best=1000,kbest=-1,ms=0;
  for(int k=0;k<n;k++){
    bool ok=false;int mask=0;
    for(int i=0;i<3;i++){
      auto q=val[k][i];
      auto hworld=q-X[i]*x-Y[i]*y-Z[i]*z;
      if((b.high[i]>>k&1)||(b.low[i]>>k&1)){ok=true;break;}
      bool lo=allow[k]&(1<<i),hi=allow[k]&(8<<i);
      if(lo&&hworld.l<-H&&q.l<0&&(q-H*Y[i]).l<0&&((mode<3||mode==5)||(q-H*Z[i]).l<0)&&b.l[i]+q.l<0&&!(block[k]&b.high[i]))mask|=1<<i;
      if(hi&&hworld.h>H&&q.h>0&&((mode<3||mode==5)||(q-H*Z[i]).h>0)&&(q-H*Y[i]).h>0&&b.h[i]+q.h>K&&!(block[k]&b.low[i]))mask|=8<<i;
    }
    if(ok)continue;
    if(!mask)return false;
    int count=__builtin_popcount(mask);
    if(count<best){best=count;kbest=k;ms=mask;if(best==1)break;}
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
      P p(0,500,0);
      I w=X[i]*p.x+Y[i]*p.y+Z[i]*p.z;init.l[i]=max(0LL,-w.h);init.h[i]=min(K,K-w.l);
      if((mode==3||mode==4)){init.l[i]=max(init.l[i],-(H*Z[i]).h);init.h[i]=min(init.h[i],K-(H*Z[i]).l);}
      for(int j=0;j<cnt;j++){
        auto p=prescribed[j];I a=X[i]*p.x+Y[i]*p.y+Z[i]*p.z;
        init.l[i]=max(init.l[i],-a.h);init.h[i]=min(init.h[i],K-a.l);
      }
      if(init.l[i]>init.h[i])return false;
    }
    for(int k=0;k<n;k++){
      allow[k]=0;
      for(int i=0;i<3;i++){
        bool lo=true,hi=true;
        for(int j=0;j<cnt;j++){
          auto p=prescribed[j]; I w=X[i]*(pts[k].x-p.x)+Y[i]*(pts[k].y-p.y)+Z[i]*(pts[k].z-p.z);
          if(w.l>=0)lo=false;
          if(w.h<=0)hi=false;
        }
        if(lo)allow[k]|=1<<i;if(hi)allow[k]|=8<<i;
      }
      block[k]=0;
      for(int j=0;j<n;j++)if(near[k][j])block[k]|=1ULL<<j;
      for(int i=0;i<3;i++)val[k][i]=X[i]*pts[k].x+Y[i]*pts[k].y+Z[i]*pts[k].z;
    }
    maxnt=nt+(current<24?100:800);return rec(init);
 }
};
int dep=0;long long nodes=0;
void visit(I a,I b,I g,int sx,int sy,int e,int depth=0){
 current=depth;nodes++; if(nodes>200000)throw 1; dep=max(dep,depth);
 if(depth>=8){Problem q;if(!q.possible(a,b,g,sx,sy,e))return;}
 I l[]={a,b,g};int i=depth%3;I p=l[i];N m=(p.l+p.h)/2;
 if(m==p.l||depth>=48){fprintf(stderr,"Unresolved box: mode %d depth %d %lld %lld %lld signs %d %d %d.\n",mode,depth,a.l,b.l,g.l,sx,sy,e);throw 1;}
 l[i]=I(p.l,m);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
 l[i]=I(m,p.h);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
}

int main(){
int maxd;
while(scanf("%d%d%d",&maxd,&cnt,&n)==3){
 auto read=[](){int x,y,z;if(scanf("%d%d%d",&x,&y,&z)!=3)abort();return P(x-500,y,z);};
 if(n<1||n>64||cnt>12)abort();
 for(int i=0;i<cnt;i++)prescribed[i]=read();
 for(int i=0;i<n;i++)list0[i]=read();
 mode=maxd;pts=list0;nodes=nt=dep=0;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)near[i][j]=dst(pts[i],pts[j])<=K*K;
 try{
 for(int sx:{1,-1})for(int sy:{1,-1})for(int e:{1,-1})
   visit({0,415*K/1000},{0,415*K/1000},{0,415*K/1000},sx,sy,e);
 printf("1 %lld %lld %d\n",nodes,nt,dep);
 }catch(int){printf("0 %lld %lld %d\n",nodes,nt,dep);}
 fflush(stdout);
}
}
