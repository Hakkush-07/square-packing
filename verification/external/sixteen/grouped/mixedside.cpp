// Neighbouring single face owner. See ../ownership.md.
// Coordinates relative to (.5,0,0) given in thousandths. Integer intervals at scale 10^7.
// Uses the same violation tests as the previous 17-cube verifier, with quaternion boxes.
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
struct P{N x,y,z;constexpr P(N a,N b,N c):x(a*(K/1000)),y(b*(K/1000)),z(c*(K/1000)){}};
constexpr P opposite[]={{-1000,0,0},
{-500,-500,0},
{-500,0,-500},
{-500,0,500},
{-500,500,0},
{0,-600,-200},
{0,-600,0},
{0,-600,200},
{0,-600,600},
{0,-500,-200},
{0,-500,0},
{0,-500,200},
{0,-200,-600},
{0,-200,-500},
{0,0,-600},
{0,0,-500},
{0,0,500},
{0,200,-600},
{0,200,-500},
{0,500,-500},
{0,600,-500},
{0,775,-500},
{50,-300,500},
{50,-250,550},
{100,-600,500},
{100,-500,-200},
{100,-500,0},
{100,-500,200},
{100,-500,600},
{100,-200,-500},
{100,-200,500},
{100,0,-500},
{100,200,-500},
{100,500,-500},
{100,600,-500},
{100,775,-500},
{275,500,-500},
{275,600,-500},
{275,775,-500},
{100,500,600},
{0,600,600},
{100,600,500},
{100,500,500},
{0,500,500}};
P list0[]={
{0,600,600},{0,520,500},{5,0,-230},{5,150,-230},{5,250,-230},{5,300,-230},{5,320,-230},
{0,-500,0},{0,0,-500},{0,0,500},
{-500,-500,0},{-500,500,0},{-500,0,-500},{-500,0,500},
{100,600,-500},{0,-500,200},{0,-500,-200},{0,-600,200},{0,-600,-200},{100,-500,200},{100,-500,-200},{0,-680,0},{180,-500,0},{0,200,-500},{0,-200,-500},{0,200,-600},{0,-200,-600},{100,200,-500},{100,-200,-500},{0,0,-680},{180,0,-500},{0,500,-500},{0,775,-500},{0,600,-500},{100,500,-500},{275,500,-500},{275,775,-500},{100,775,-500},{275,600,-500},{100,600,-500}};
constexpr int nmax=64;
const P *pts;
int n;
N dst(P x,P y){return (x.x-y.x)*(x.x-y.x)+(x.y-y.y)*(x.y-y.y)+(x.z-y.z)*(x.z-y.z);}
bool near[nmax][nmax];
struct Box{N l[3],h[3];unsigned long long high[3],low[3];};
int current;long long nt=0;
static_assert(nmax<=64);
int mode;
struct Problem{
 I X[3],Y[3],Z[3];
 I val[nmax][3];unsigned long long block[nmax];
 N d; long long maxnt;
 bool rec(Box b){
  if(nt++>maxnt)return true;
  I x,y,z; for(int pass=0;pass<2;pass++){x=0;y=0;z=0;
  for(int i=0;i<3;i++){I v=5000000LL-I(b.l[i],b.h[i]);x=x+X[i]*v;y=y+Y[i]*v;z=z+Z[i]*v;}
  if((mode<3||mode==5)){
  x.l=max(x.l,-1000000LL);x.h=min(x.h,d);
  y.l=max(y.l,-3661000LL);y.h=min(y.h,4000000LL);
  z.l=max(z.l,-5000000LL);z.h=min(z.h,5000000LL);
  if(x.l>x.h||y.l>y.h||z.l>z.h)return false;
  auto sq=[](N p){return p*p;};

  if(sq(mag(x).h)+sq(mag(y).h)<sq(2070000LL))return false;
  if(sq(mag(y).h)+sq(H-mag(z).l)<sq(3930000LL))return false;
  if(y.l>=3700000LL&&mag(z).l>=3000000LL)return false;
  if(mag(y).l>x.h+H||mag(z).l>x.h+H)return false;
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
      if(hworld.l<-H&&q.l<0&&(q-H*Y[i]).l<0&&((mode<3||mode==5)||(q-H*Z[i]).l<0)&&b.l[i]+q.l<0&&!(block[k]&b.high[i]))mask|=1<<i;
      if(hworld.h>H&&q.h>0&&((mode<3||mode==5)||(q-H*Z[i]).h>0)&&(q-H*Y[i]).h>0&&b.h[i]+q.h>K&&!(block[k]&b.low[i]))mask|=8<<i;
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
      P p(0,500,0);
      I w=X[i]*p.x+Y[i]*p.y+Z[i]*p.z;init.l[i]=max(0LL,-w.h);init.h[i]=min(K,K-w.l);
      if((mode==3||mode==4)){init.l[i]=max(init.l[i],-(H*Z[i]).h);init.h[i]=min(init.h[i],K-(H*Z[i]).l);}
      for(int k=0;k<3;k++)for(int sigma:{-1,1}){I u=(k==2?1000000LL:0LL)*X[i]+(k==1?6000000LL:5000000LL)*Y[i]+(sigma*2000000LL)*Z[i];init.h[i]=min(init.h[i],K-u.l);init.l[i]=max(init.l[i],-u.h);}
      I v=X[i]*1000000LL+Y[i]*6000000LL+Z[i]*H;
      init.h[i]=min(init.h[i],K-v.l);init.l[i]=max(init.l[i],-v.h);
      if(init.l[i]>init.h[i])return false;
    }
    for(int k=0;k<n;k++){
      block[k]=0;
      for(int j=0;j<n;j++)if(near[k][j])block[k]|=1ULL<<j;
      for(int i=0;i<3;i++)val[k][i]=X[i]*pts[k].x+Y[i]*pts[k].y+Z[i]*pts[k].z;
    }
    maxnt=nt+(current<24?300:300000);return rec(init);
 }
};
int dep=0;long long nodes=0;
void visit(I a,I b,I g,int sx,int sy,int e,int depth=0){
 current=depth;nodes++; dep=max(dep,depth);
 if(depth>=8){Problem q;if(!q.possible(a,b,g,sx,sy,e))return;}
 I l[]={a,b,g};int i=depth%3;I p=l[i];N m=(p.l+p.h)/2;
 if(m==p.l||depth>=48){fprintf(stderr,"Unresolved box: mode %d depth %d %lld %lld %lld signs %d %d %d.\n",mode,depth,a.l,b.l,g.l,sx,sy,e);exit(1);}
 l[i]=I(p.l,m);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
 l[i]=I(m,p.h);visit(l[0],l[1],l[2],sx,sy,e,depth+1);
}
template<size_t count> void run(int id,const P (&data)[count]){
 static_assert(count<=64);
 mode=id;n=count;pts=data;nodes=nt=dep=0;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)near[i][j]=dst(pts[i],pts[j])<=K*K;
 for(int sx:{1,-1})for(int sy:{1,-1})for(int e:{1,-1})
   visit({0,415*K/1000},{0,415*K/1000},{0,415*K/1000},sx,sy,e);
 printf("Test %d (%d excluded points): %lld boxes, %lld assignments, depth %d\n",id,n,nodes,nt,dep);fflush(stdout);
}



int main(){run(0,list0);list0[0]=P(100,500,600);run(1,list0);}
