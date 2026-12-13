// Cross-edge height elimination with extra missed midpoints. See ../ownership.md.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
using N = long long;
using Wide = __int128;
constexpr N S = 100000000;             // one unit
constexpr N per = S/1000;              // one thousandth
struct I {
    N l,h;
    I():l(0),h(0){}
    explicit I(N t):l(t),h(t){}
    I(N x,N y):l(x),h(y){}
};
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
I operator-(I a){return {-a.h,-a.l};}
I operator*(I a,I b){
    N p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,t=a.h*b.h;
    N m=min({p,q,r,t}), M=max({p,q,r,t});
    return {(m-(m<0?S-1:0))/S,(M+(M>0?S-1:0))/S};
}
I signmul(int e,I x){return e==1? x : -x;}
I mag(I a){return {max({N(0),a.l,-a.h}),max(a.h,-a.l)};}
N trig(N t,bool sine,bool ceil){
    N den=S*S+t*t, num=sine? 2*t*S : S*S-t*t;
    return N((Wide(num)*S+(ceil?den-1:0))/den);
}
I sn(I a){return {trig(a.l,true,false),trig(a.h,true,true)};}
I cs(I a){return {trig(a.h,false,false),trig(a.l,false,true)};}
const I one(S),half(S/2),base(45*per),rate(200*per),zero(0);

struct Orientation {
    I X[3],Y[3],Z[3],D[2];
    int det;
    Orientation(I a,I b,I g,int sx,int sy,int e):det(e){
        I c=cs(a),s=sn(a), A=signmul(sx,cs(b)),B=signmul(sy,sn(b));
        I U=cs(g),V=sn(g);
        X[0]=s*A; X[1]=-c*A*U-signmul(e,B*V); X[2]=-c*A*V+signmul(e,B*U);
        Y[0]=s*B; Y[1]=-c*B*U+signmul(e,A*V); Y[2]=-c*B*V-signmul(e,A*U);
        Z[0]=c; Z[1]=s*U; Z[2]=s*V;
        D[0]=one-half*(mag(X[0])+mag(X[1])+mag(X[2]));
        D[1]=one-half*(mag(Y[0])+mag(Y[1])+mag(Y[2]));
    }
    // i is the column violated by the single upper point.

    bool possible(int i,I u,I v,N delta)const{
        I px((u.l<0?170:275)*per), py((v.l<0?170:275)*per);
        auto common=[&](int f,int j){
            if(f==j)return zero;
            int o=3-f-j, e=((j-f+3)%3==1?det:-det);
            return (Z[j]-half)*Z[f]-half*Z[j]+signmul(e,Y[o]*u-X[o]*v);
        };
        N lo=-367*per,hi=500*per;
        auto lower=[&](I lhs,int k){
          if(lhs.l==0 && Z[k].l<=0)return -S;
          if(lhs.l>=0)return min(S,lhs.l*S/max(1LL,Z[k].h)-1);
          if(Z[k].l<=0)return -S;
          return max(-S,lhs.l*S/Z[k].l-1);
        };
        auto upper=[&](I lhs,int k){return -lower(-lhs,k);};
        I vy=delta?I(70*per):I(20*per),d=I(delta);
        hi=min(hi,upper(X[i]*(-u)+Y[i]*(vy-v)+(half+d)*Z[i]-half,i));
        for(int j=0;j<3;j++){
          I W=X[j]*(I(100*per)-u)+Y[j]*(I(100*per)-v)+half*Z[j];
          lo=max(lo,lower(W-half,j));
          hi=min(hi,upper(W+half,j));
        }
        I ci[3];
        for(int j=0;j<3;j++) ci[j]=common(i,j)+Z[j]*(vy*Y[i]+d*Z[i]);
        auto bottom=[&](I p,I q){
            N lmin=S;
            for(int j=0;j<3;j++){
                if(Z[j].h<min({p.l,q.l,19*per})/2)continue;
                I G=p*X[j]+q*Y[j];
                if(i==j){
                    if((Z[i]-one-G+vy*Y[i]+d*Z[i]).h<=0)continue;
                }else if((ci[j]-Z[i]*G).h<=0)continue;

                auto project=[&](bool axis,const I*L,const I*H){
                    if(L[i].h>=-940*per)return true;
                    for(int m=0;m<3;m++)if(m!=i)for(int e:{-1,1}){
                        I P=signmul(e,Z[m]), Q=signmul(-e,H[m]);
                        if(Q.h<=0)continue;
                        I T=Z[j]*(half*L[i]+half*Q+(axis?vy*P:zero)+d*Q)+Q*(half*Z[j]-half-G)
                           +(Q*X[j]-(axis?zero:Z[j]*P))*u
                           +(Q*Y[j]-(axis?Z[j]*P:zero))*v;
                        if(T.h>0)return true;
                    }
                    return false;
                };
                if(!project(true,X,Y)||!project(false,Y,X))continue;
                lmin=min(lmin,lower(G-X[j]*u-Y[j]*v-half*Z[j]+half,j));
            }
            lo=max(lo,lmin);
            return lo<=hi;
        };
        I t(20*per),m(100*per);
        if(!bottom(t,I(124*per))||!bottom(m,I(140*per))||!bottom(px,t)||!bottom(t,t)||!bottom(m,m))return false;
        for(N a:{1,2,5,10,20,50,100,120,140}){
            I d(per*a);
            if(a<=100&&!bottom(d,d))return false;
            if(u.l>=250*per){
                I h(505*per-405*per*max(0LL,a-20)/120);
                if(!bottom(h,d))return false;
            }
        }
        if(!bottom(zero,t)||!bottom(zero,I(120*per)))return false;
        for(int a=0;a<2;a++) for(int b=-1;b<=1;b++){
           I p=a?zero:-half,q=a?-half:zero;
           bool outside=false;
           for(int j=0;j<3;j++){
               I z=signmul(b,half);
               if(!b)z=zero;
               if(mag(X[j]*(p-u)+Y[j]*(q-v)+Z[j]*(z-I(lo,hi))).h>S/2)outside=true;
           }
           if(!outside)return false;
        }
        return true;
    }
    bool ruled_out(bool a1,bool fine)const{
        if(Z[1].l>Z[0].h || Z[1].h<50*per)return true;
        for(int i=0;i<3;i++){
             // first point ends at W
            if((X[i]+I(800*per)*Y[i]).l>=0)continue;
            for(int o=0;o<(fine?144:9);o++){
                auto span=[](int i,N d){return i==0?I(-100*per,0):i==1?I(0,min(d,250*per)):I(250*per,min(S/2,d));}; I u=span(o%3,D[0].h);
                I v=span(o/3%3,D[1].h); if(fine){
                     auto part=[](I a,int k){ return I(a.l+(a.h-a.l)*k/4,a.l+(a.h-a.l)*(k+1)/4); };
                     u=part(u,o/9%4);v=part(v,o/36);
                }
                 if(u.l>u.h||v.l>v.h)continue;
                if(!possible(i,u,v,0))continue;
                 bool ok=false;
                 for(int k=0;k<3;k++){
                     if((I(100*per)*X[k]+I(30*per)*Y[k]-I(5*per)*Z[k]).l>=0)continue;
                     if(possible(k,u,v,5*per)){ok=true;break;}
                 }
                 if(ok){if(a1>0)printf("i%d u%lld..%lld v%lld..%lld\n",i,u.l,u.h,v.l,v.h);return false;}
            }
        }
        return true;
    }
};
N nodes=0;
int depth=0;
void visit(I a,I b,I g,int sx,int sy,int e,int level){
    ++nodes; depth=max(depth,level);
    if(Orientation(a,b,g,sx,sy,e).ruled_out(level>=60,level>=32))return;
    I param[]={a,b,g};
    I &x=param[level%3];
    N L=x.l,R=x.h,M=(L+R)/2;
    if(M==L||level>=60){printf("angle %lld %lld %lld %d %d %d nodes%lld\n",a.l,b.l,g.l,sx,sy,e,nodes);fprintf(stderr,"Unresolved orientation.\n");exit(1);}
    x=I(L,M); visit(param[0],param[1],param[2],sx,sy,e,level+1);
    x=I(M,R); visit(param[0],param[1],param[2],sx,sy,e,level+1);
}
int main(){
    for(int sx:{-1,1})for(int sy:{-1,1})for(int e:{-1,1}){
        N before=nodes;
        visit(I(0,520*per),I(0,S),I(0,415*per),sx,sy,e,0);
        printf("signs %2d %2d %2d: %lld nodes\n",sx,sy,e,nodes-before);
        fflush(stdout);
    }
    printf("crossedge: passed %lld nodes, maximum depth %d\n",nodes,depth);
}
