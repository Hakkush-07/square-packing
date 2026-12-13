// Exhaustive proof of the cross-edge constraint for Z[1] >= 1/20.
// All intervals are closed. No floating point operations.
// g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover edgefull.cpp -o edgefull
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
const I one(S),half(S/2),base(80*per),rate(200*per),zero(0);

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

    bool possible(int i,I u,I v)const{
        I px((u.l<0?170:275)*per), py((v.l<0?170:275)*per);
        auto common=[&](int f,int j){
            if(f==j)return zero;
            int o=3-f-j, e=((j-f+3)%3==1?det:-det);
            return (Z[j]-half)*Z[f]-half*Z[j]+signmul(e,Y[o]*u-X[o]*v);
        };
        I ci[3];
        for(int j=0;j<3;j++) ci[j]=common(i,j)+I(20*per)*Z[j]*Y[i];
        auto bottom=[&](I p,I q){
            for(int j=0;j<3;j++){
                if(Z[j].h<min({p.l,q.l,19*per})/2)continue;
                I G=p*X[j]+q*Y[j];
                if(i==j){
                    if((Z[i]-one-G+I(20*per)*Y[i]).h<=0)continue;
                }else if((ci[j]-Z[i]*G).h<=0)continue;

                auto project=[&](bool axis,const I*L,const I*H){
                    if(L[i].h>=-940*per)return true;
                    for(int m=0;m<3;m++)if(m!=i)for(int e:{-1,1}){
                        I P=signmul(e,Z[m]), Q=signmul(-e,H[m]);
                        if(Q.h<=0)continue;
                        I T=Z[j]*(half*L[i]+half*Q+(axis?I(20*per)*P:zero))+Q*(half*Z[j]-half-G)
                           +(Q*X[j]-(axis?zero:Z[j]*P))*u
                           +(Q*Y[j]-(axis?Z[j]*P:zero))*v;
                        if(T.h>0)return true;
                    }
                    return false;
                };
                if(!project(true,X,Y)||!project(false,Y,X))continue;
                return true;
            }
            return false;
        };
        I t(20*per),m(100*per);
        if(u.l>0&&!bottom(I(505*per),I(20*per)))return false;
        if(!(bottom(px,py)&&bottom(m,m)&&bottom(t,t)&&bottom(px,t)&&bottom(t,py)))return false;
        for(N a:{1,2,5,10,20,50,100,150}){
            I d(per*a);
            if(!bottom(d,d))return false;
            if(u.l>0){
                I h((524*per-d.l*93/100));
                if(!bottom(h,d))return false;
            }
        }
        return true;
    }
    bool ruled_out()const{
        if(Z[1].l>Z[0].h || Z[1].h<50*per)return true;
        for(int i=0;i<3;i++){
             // first point ends at W
            if((X[i]+I(800*per)*Y[i]).l>=0)continue;
            for(int o=0;o<9;o++){
                auto span=[](int i,N d){return i==0?I(-100*per,0):i==1?I(0,min(d,250*per)):I(250*per,min(S/2,d));}; I u=span(o%3,D[0].h);
                I v=span(o/3,D[1].h); if(u.l>u.h||v.l>v.h)continue;
                if(possible(i,u,v))return false;
            }
        }
        return true;
    }
};
N nodes=0;
int depth=0;
void visit(I a,I b,I g,int sx,int sy,int e,int level){
    ++nodes; depth=max(depth,level);
    if(Orientation(a,b,g,sx,sy,e).ruled_out())return;
    I param[]={a,b,g};
    I &x=param[level%3];
    N L=x.l,R=x.h,M=(L+R)/2;
    if(M==L){fprintf(stderr,"Unresolved orientation.\n");exit(1);}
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
