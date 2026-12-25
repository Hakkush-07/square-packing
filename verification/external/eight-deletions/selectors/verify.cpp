// Finite selector certificate for s(281) = 17 and s(316) = 18. See PROOF.md and NOTICE.
// Derived from H. Karakus (seven deletions) and J. de Winter (refit).
// Modified for two quadrant functions, half-height rows, tilted bands,
// adaptive bisection and local corrections. Compile with assertions.
// The floating square-root estimate is corrected by integer comparisons.
#ifdef NDEBUG
#error need assertions
#endif
#include <cassert>
#include <algorithm>
#include <string>
#include <fstream>
#include <iostream>
#include <vector>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <atomic>
#include <thread>
#include <utility>
using namespace std;
using I=int64_t; using L=__int128;
constexpr I E=1LL<<26, G=20*E,H=10*E,D=1LL<<27, REC=1LL<<32;
constexpr int Max=380;
static_assert((I(-3)>>1)==-2, "arithmetic right shift required");
int K,N; I target, fieldCost;
int cells;
I credit[170][170]={};
struct Row {
 I a,b,f,g,c,d; // f+, f- at 1, then shift corrections towards slopes 1/8,8
 I w[Max],p[Max+1];int first,last;
 bool shifted,bent;
};
vector<Row> rows[Max+1];
static void load(const char *path){
 ifstream F(path);int n;
 assert(F>>K>>n>>target);
 assert((K==17||K==18)&&target==997920000&&n>0&&n<5000);
 cells=(K-1)*10; N=K*20; I cost=0;
 for(int j=0;j<n;j++){
    I height,a,b,f,g,c,d;
    assert(F>>height>>a>>b>>f>>g>>c>>d);
    assert(height>0&&height<=N/2*E&&height%E==0);
    for(I x:{a,b,f,g,c,d})assert(-G/4<=x&&x<=G/4);
    I w[Max]; for(int i=0;i<N/2;i++){assert(F>>w[i]);assert(0<=w[i]&&w[i]<=100000000);cost+=8*w[i];}
    for(int r=0;r<2;r++){
      Row s{};
      s.a=a;s.b=b;s.f=f;s.g=g;s.c=c;s.d=d;
      s.bent=f||g||c||d;s.shifted=s.bent||a||b;
      bool sym=a==b&&f==c&&g==d;
      auto add=[&](Row& v){
       v.first=N;v.last=0;
       for(int i=0;i<N;i++){
        v.p[i+1]=v.p[i]+v.w[i];
        if(v.w[i]){v.first=min(i,v.first);v.last=i+1;}
       }
       if(v.last)rows[height/E].push_back(v);
      };
      for(int i=0;i<N/2;i++){s.w[i]=w[i];s.w[N-i-1]=sym?w[i]:0;}
      add(s);
      if(!sym){
        reverse(s.w,s.w+N);swap(s.a,s.b);swap(s.f,s.c);swap(s.g,s.d);
        add(s);
      }
      height=N*E-height;swap(a,b);swap(f,c);swap(g,d);
      a=-a;b=-b;f=-f;g=-g;c=-c;d=-d;
    }
 }
 string extra; assert(!(F>>extra));
 assert(cost<(K*K-8)*target);
 fieldCost=cost;
 // Uniform bound used in the overflow estimate, including reflected copies.
 I M[Max+1]={};
 for(int i=0;i<N;i++)for(auto &s:rows[i])M[i]+=s.p[N];
 for(int j=0;j<N;j++){
    I w=0;
    for(int i=j;i<min(N,j+32);i++)w+=M[i];
    assert(w<=22000000000LL);
 }
}
static void bonuses(const char* path){
 ifstream f(path); int count;
 assert(f>>count); assert(0<=count&&count<=cells*cells);
 I bonus=0;
 for(int z=0;z<count;z++){
    int x,y; I w;
    assert(f>>x>>y>>w);
    // Relative to (1/2,1/2), point coordinates are in units 1/40.
    // A reflected image is counted each time, even at a symmetry axis.
    assert(0<=x&&x<=2*cells&&0<=y&&y<=2*cells&&0<w&&w<target);
    bonus+=8*w;
    for(int swapXY:{0,1})for(int a:{x,4*cells-x})for(int b:{y,4*cells-y}){
       int u=swapXY?b:a,v=swapXY?a:b;
       for(int i=0;i<cells;i++)for(int j=0;j<cells;j++){
          int dx=1+abs(2*i+1-u),dy=1+abs(2*j+1-v);
          if(dx*dx+dy*dy<=400)credit[i][j]+=w;
       }
    }
 }
 string extra; assert(!(f>>extra));
 cout<<"field "<<fieldCost<<"  bonuses "<<bonus<<"  total "<<fieldCost+bonus<<" / "<<target
     <<"  headroom "<<(K*K-8)*target-fieldCost-bonus<<endl;
 assert(fieldCost+bonus<(K*K-8)*target);
}
static inline I fl(I a,I b){return a/b-((a%b)<0);}
static inline I ceilq(L x,I d){assert(x>=0);return (x+d-1)/d;}
struct Axis{I q,z;I lo(I t)const{return q+((z*t)>>27);} I hi(I t)const{return q-((-z*t)>>27);}};
struct Band{Axis a,b;};
struct Box{Band x,y;I a,b;};
// Endpoint rounding for one interval of slopes. See Section 5.
struct Turn {
 I t,hs,w,rd,ru,diag,ps,ns,rec,z;
 void set(I j,I jj,I loss){
    t=j; I u=H*H+25*j*j;
    hs=I(sqrt(double(u))); while(hs*hs>u)hs--;while((hs+1)*(hs+1)<=u)hs++;
    w=G*(5*j)/(G+2*(hs+1)); // G*t/(2*(1+sigma))
    rd=G*(H+5*j)/(2*(hs+1));
    ru=1+G*(H+5*j)/(2*hs);
    diag=G*G/(2*(hs+1))-loss;
    ps=L(G)*5*(8*D+j+abs(D-8*j))/(2*(hs+1));
    ns=L(G)*5*(9*D+7*j)/(2*(hs+1));
    rec=L(4)*REC*D*jj/((j+jj)*(j+jj));
    z=min(7*t,D-t);
 }
};
struct Slope {
 Turn u[2];I a,b,delta;
 Slope(I a,I b):a(a),b(b),delta(b-a){
   I loss=b<=D/2?0:ceilq(L(G)*delta*delta,8*D*D);
   assert(0<=a&&a<b&&b<=D&&(b<=D/8||a>=D/8));
   u[0].set(a,b,loss);u[1].set(b,a,loss);
   if(!a){u[0].rec=2*REC*D/b;u[1].rec=REC*D/b;}
 }
};
static inline I steep(I r,const Turn &u){
 if(r<0){ assert(u.t>0);return fl(r*D,u.t);}
 if(r>G)r=G;
 if(u.rec>8*REC && r>=G/4)return 2*G;
 return min<I>(2*G,(L(r)*u.rec)>>32);
}
struct Dir{
 I xl[4],xu[4],yl[4],yu[4],z1[4],z2[4],ys[2],yz[2],y0,y1,x0,x1;
 void init(const Slope&p,Band X,Band Y){
   Axis x[2]={X.a,X.b},y[2]={Y.a,Y.b};
   y0=x0=100*G;y1=x1=-100*G;
   for(int k=0;k<2;k++){
     ys[k]=y[k].q;yz[k]=y[k].z;
     I loss1=ceilq(L(max<I>(0,y[k].z+G/4))*p.delta*p.delta,4*D*D);
     I loss2=ceilq(L(max<I>(0,-y[k].z+G/4))*p.delta*p.delta,4*D*D);
     for(int j=0;j<2;j++){
       int i=j*2+k;I t=p.u[j].t;
       xl[i]=x[k].lo(t);xu[i]=x[k].hi(t);
       yl[i]=y[k].lo(t);yu[i]=y[k].hi(t);
       x0=min(x0,xl[i]);x1=max(x1,xu[i]);y0=min(y0,yl[i]);y1=max(y1,yu[i]);
       z1[i]=p.u[j].hs-loss1;
       z2[i]=p.u[j].hs-loss2;
     }
   }
 }
};
struct Corner{I v[8];};
// Use a common subset of signed terms at every vertex.
struct Sum{
 I total[8]={};vector<Corner> extras;
 void add(Corner &v){
   I lo=v.v[0],hi=lo;
   for(I x:v.v){lo=min(lo,x);hi=max(hi,x);}
   if(lo>=0){for(int i=0;i<8;i++)total[i]+=v.v[i];}
   else if(hi>0)extras.push_back(v);
 }
 I lower(I goal){
    I low=*min_element(total,total+8);
    if(low>=goal*E)return low;
    for(int i=0;i<8;i++){
       I t=total[i];for(auto&v:extras)t+=max<I>(0,v.v[i]);
       if(t<goal*E)return low;
    }
    // choose complete signed pieces by a greedy improvement
    while(low<goal*E){
        int k=min_element(total,total+8)-total,at=-1;
        for(int i=0;i<(int)extras.size();i++){
          auto&v=extras[i];if(v.v[k]+total[k]<=low)continue;
          I val=v.v[0]+total[0];
          for(int j=1;j<8;j++)val=min(val,v.v[j]+total[j]);
          if(val>low){low=val;at=i;}
        }
        if(at<0)break;
        for(int j=0;j<8;j++)total[j]+=extras[at].v[j];
        extras[at]=extras.back();extras.pop_back();
    }
    return low;
 }
};
// A guaranteed right endpoint and an upper bound for the left at
// each of the eight parameter vertices. See Section 6 for clipping.
struct Chord {
 I l[8],r[8];
 void pay(const Row &s,Sum& sum)const{
    I l0=l[0],l1=l[0],r0=r[0],r1=r[0];
    for(int i=1;i<8;i++){l0=min(l0,l[i]);l1=max(l1,l[i]);r0=min(r0,r[i]);r1=max(r1,r[i]);}
    if(r0< -2*G||l1>N*E+2*G)return;
    if(r1<=l0||r1<=s.first*E||l0>=s.last*E)return;
    if(r0>l1 && l0>0&&r1<N*E){
       if((r0>>26)==(r1>>26)&&(l0>>26)==(l1>>26)){
         I u=r0>>26,v=l0>>26;
         I base=(s.p[u]-s.p[v])*E;
         for(int i=0;i<8;i++)sum.total[i]+=base+(r[i]-u*E)*s.w[u]-(l[i]-v*E)*s.w[v];
         return;
       }
       int u=r0>>26,v=(l1-1)>>26;
       I base=(s.p[u]-s.p[v])*E+(r0-u*E)*s.w[u]-(l1-v*E)*s.w[v];
       for(int i=0;i<8;i++)sum.total[i]+=base;
       I w=s.w[u];
       for(int j=u;j*E<r1;j++){
         I a=max(r0,j*E),b=(j+1)*E;
         w=min(w,s.w[j]);
         for(int i=0;i<8;i++)sum.total[i]+=w*(min(b,r[i])-a>0?min(b,r[i])-a:0);
         if(s.w[j]>w){
            Corner e; for(int i=0;i<8;i++)e.v[i]=(s.w[j]-w)*(min(b,r[i])-a);
            sum.add(e);
         }
       }
       w=s.w[v];
       for(int j=v;(j+1)*E>l0;j--){
         I b=min(l1,(j+1)*E),a=j*E;
         w=min(w,s.w[j]);
         for(int i=0;i<8;i++)sum.total[i]+=w*max<I>(0,b-max(a,l[i]));
         if(s.w[j]>w){
            Corner e;for(int i=0;i<8;i++)e.v[i]=(s.w[j]-w)*(b-max(a,l[i]));
            sum.add(e);
         }
       }
    }else{
       for(int j=max<I>(s.first,l0>>26);j<s.last&&j*E<r1;j++){
         if(!s.w[j])continue;
         Corner e;
         for(int i=0;i<8;i++)e.v[i]=s.w[j]*(min(r[i],(j+1)*E)-max(l[i],j*E));
         sum.add(e);
       }
    }
 }
};
static void scan(const Slope&p,const Dir &d,Sum&sum,bool vert){
 int xl=max<I>(0,(d.x0-15*E)>>26), xr=min<I>(N,(d.x1+16*E)>>26);
 int low=max<I>(1,(d.y0-p.u[1].ru+E-1)>>26),high=min<I>(N-1,(d.y1+p.u[1].ru)>>26);
 for(int ih=low;ih<=high;ih++){
   I h=ih*E;
   if(rows[ih].empty())continue;
   I vr[4],vl[4],sa[4],sb[4],aa[4],bb[4];
   bool inside=true;
   if(!p.a&&(max(d.ys[0],d.ys[1])>h+H||min(d.ys[0],d.ys[1])<h-H))continue;
   for(int i=0;i<4;i++){
     const Turn &u=p.u[i/2];
     I y=d.ys[i%2]-h,z=d.yz[i%2],t=u.t;
     vr[i]=d.yu[i]-h;vl[i]=d.yl[i]-h;
     if(max(vr[i],-vl[i])>u.rd){
       I tmp=abs(y*D+z*t);
       if(L(tmp)*(2*D*D+t*t)>L(G)*(D+t)*D*D)inside=false;
     }
     sa[i]=d.z1[i]+((vl[i]*t)>>27);
     sb[i]=d.z2[i]-((vr[i]*t+D-1)>>27);
     aa[i]=u.w-z+steep(H-y,u);
     bb[i]=u.w+z+steep(H+y,u);
   }
   for(auto &s:rows[ih]){
     if((s.shifted&&!inside)||d.x1+G<=s.first*E||d.x0-G>=s.last*E||s.p[xr]==s.p[xl])continue;
     Chord ch;
     for(int i=0;i<4;i++){
       const Turn &u=p.u[i/2];I A=sa[i],B=sb[i],C=aa[i],F=bb[i];
       if(s.shifted){
          I pa=s.a*u.t+s.f*u.z;
          A-=((pa+D-1)>>27);B+=pa>>27;
          // q(t)/t = b + d*min(7,1/t-1) is NOT affine beyond 1/8.
          if(p.b<=D/8){
             C+=s.b+7*s.d;F-=s.b+7*s.d;
          } else if(s.d==0){
             C+=s.b;F-=s.b;
          } else{
             I y=d.ys[i%2]-h,z=d.yz[i%2];
             C=u.w-z+steep(H-y+s.d,u)+s.b-s.d;
             F=u.w+z+steep(H+y-s.d,u)-s.b+s.d;
          }
          A=min({A,u.rd,u.diag+vl[i]-s.a,u.diag-vr[i]+s.b});
          B=min({B,u.rd,u.diag-vr[i]+s.a,u.diag+vl[i]-s.b});
          if(s.bent){
             A=min({A,(u.ps+vl[i]-s.a-7*s.f)>>3,(u.ns-vr[i]+s.b+7*s.c)>>3,u.ns+8*vl[i]-s.a-7*s.g,u.ps-8*vr[i]+s.b+7*s.d});
             B=min({B,(u.ps-vr[i]+s.a+7*s.f)>>3,(u.ns+vl[i]-s.b-7*s.c)>>3,u.ns-8*vr[i]+s.a+7*s.g,u.ps+8*vl[i]-s.b-7*s.d});
          }
       }
       A=min(A,C);B=min(B,F);
       for(int j=0;j<2;j++){
         int at=(i/2)*4+(vert?(i%2)*2+j:j*2+i%2);
         ch.r[at]=d.xl[i/2*2+j]+A;
         ch.l[at]=d.xu[i/2*2+j]-B;
       }
     }
     ch.pay(s,sum);
   }
 }
}
struct Work{I count=0, goal=0;};
inline Axis flip(Axis a){return {N*E-a.q,-a.z};}
static bool cover(Box b,Work &st,int depth){

 Slope p(b.a,b.b);
 for(auto v:{&b.x,&b.y}){
    if(v->b.z==0&&v->b.q<p.u[0].rd)return true;
    if(v->a.q==H){
       // (R(t)-.5)/t is nonincreasing
       I s=2*(p.u[1].hs+1);
       I z=L(G)*G*(G+s-10*b.b)/(2*L(s)*(G+s));
       I v0=(v->b.q-H)*D+(v->b.z-z)*b.a, v1=(v->b.q-H)*D+(v->b.z-z)*b.b;
       if(max(v0,v1)<0)return true;
       if(min(v0,v1)>=0)v->a.z=max(v->a.z,z);
    }else if(!v->a.z&&!v->b.z)v->a.q=max(v->a.q,p.u[0].rd);
    for(I t:{b.a,b.b})assert((v->b.q-v->a.q)*D+(v->b.z-v->a.z)*t>=0);
 }
 Dir x,y;
 x.init(p,b.x,b.y);
 y.init(p,b.y,{flip(b.x.b),flip(b.x.a)});
 // dir y at j=0 uses upper end of b.x. Reverse back at the corners.
 swap(y.ys[0],y.ys[1]);swap(y.yz[0],y.yz[1]);
 for(int i:{0,2}){swap(y.yl[i],y.yl[i+1]);swap(y.yu[i],y.yu[i+1]);swap(y.z1[i],y.z1[i+1]);swap(y.z2[i],y.z2[i+1]);}
 Sum sum;
 st.count++;
 scan(p,x,sum,false);scan(p,y,sum,true);
 if(sum.lower(st.goal)>=st.goal*E)return true;
 I mt=(b.a+b.b)/2;
 auto size=[&](Band a){I z=a.b.z-a.a.z;return (a.b.q-a.a.q)*D+z*(z>0?b.b:b.a);};
 I wx=size(b.x),wy=size(b.y),wt=(b.b-b.a)*G;
 if(b.b<=D/32){wx=max(wx,abs(b.x.b.z-b.x.a.z)*(D/16));wy=max(wy,abs(b.y.b.z-b.y.a.z)*(D/16));}
 if(b.b-b.a<=1||depth>=100||st.count>5000000)return false;
 Box c=b;
 if(wt>=max(wx,wy)){b.b=mt;c.a=mt;}
 else{
   Band &a=wx>wy?b.x:b.y,&v=wx>wy?c.x:c.y;
   Axis mid{(a.a.q+a.b.q)/2,(a.a.z+a.b.z)/2};
   a.b=v.a=mid;
   if((mid.q-a.a.q)*D+(mid.z-a.a.z)*b.b<0||(v.b.q-mid.q)*D+(v.b.z-mid.z)*b.b<0 ||
      (mid.q-a.a.q)*D+(mid.z-a.a.z)*b.a<0||(v.b.q-mid.q)*D+(v.b.z-mid.z)*b.a<0) {
      b.x.b=c.x.b;b.y.b=c.y.b;c.x.a=b.x.a;c.y.a=b.y.a;
      b.b=mt;c.a=mt;
   }
 }
 return cover(b,st,depth+1)&&cover(c,st,depth+1);
}
// Near zero tilt, shear the subdivisions to follow a line contact.
static vector<Band> bands(int i,bool small){
 I a=(10+i)*E,b=a+E;
 if(small)return {{{a,0},{a,H}},{{a,H},{b,-H}},{{b,-H},{b,0}}};
 return {{{a,0},{b,0}}};
}
static bool root(int i,int j,int k,Work& st){
 const I t[]={0,D/32,D/8,D/4,D/2,D};
 for(auto x:bands(i,k==0))for(auto y:bands(j,k==0))if(!cover({x,y,t[k],t[k+1]},st,0))return false;
 return true;
}
struct Result{ I done=0,nodes=0,failed=0; };
static Result check(int k, unsigned threads){
 const int n=cells;
 atomic<int> next{0};
 vector<Result> res(threads);
 vector<vector<pair<int,int>>> miss(threads);
 auto task=[&](unsigned id){
    Result local;
    for(;;){
       int start=next.fetch_add(4);
       if(start>=n*n)break;
       for(int z=start;z<min(n*n,start+4);z++){
          int i=z/n,j=z%n;
          Work w;
          w.goal=max<I>(0,target-credit[i][j]);
          if(!root(i,j,k,w)){
             miss[id].emplace_back(i,j);
             local.failed++;
          }
          local.nodes+=w.count;
          local.done++;
       }
    }
    res[id]=local;
 };
 vector<thread> th;
 for(unsigned j=1;j<threads;j++)th.emplace_back(task,j);
 task(0);
 for(auto &t:th)t.join();
 Result r;
 for(unsigned j=0;j<threads;j++){
    r.done+=res[j].done;r.nodes+=res[j].nodes;r.failed+=res[j].failed;
    for(auto cell:miss[j]){
       cerr<<"UNRESOLVED "<<cell.first<<" "<<cell.second<<" "<<k<<endl;
    }
 }
 return r;
}
int main(int argc,char**argv){
 if(argc!=4){cerr<<"Usage: ./verify 17|18 cover.txt credits.txt"<<endl;return 2;}
 load(argv[2]);bonuses(argv[3]);
 assert(string(argv[1])==to_string(K));
 assert(cells==(K-1)*10);
 const unsigned n=max(1u,min(12u,thread::hardware_concurrency()));
 I open=0,done=0,nodes=0;
 for(int k:{4,3,2,1,0}){
    auto r=check(k,n);
    open+=r.failed;nodes+=r.nodes;done+=r.done;
    cout<<"band "<<k<<" roots "<<r.done<<" nodes "<<r.nodes<<" open "<<r.failed<<endl;
 }
 cout<<"summary "<<done<<" nodes "<<nodes<<" open "<<open<<endl;
 if(open||done!=5*cells*cells)return 1;
 cout<<"PASS s("<<K*K-8<<") = "<<K<<endl;
 return 0;
}
