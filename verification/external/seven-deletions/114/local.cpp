// Recheck the twelve roots assigned ordinary line segments.
// Each MARK reports cell i j k, closed segment x0 x1 y0 y1, lower weight,
// and guaranteed excess of every other disjoint tilted tile reaching it.
#include "core.hpp"
#include "neighbors.hpp"
#include "interior.hpp"
#include "walls.hpp"

static void report(int i,int j,int k,Body P,I surplus) {
    bool hor=P.y.l==P.y.h;
    Seg z=hor?P.x:P.y;
    I u=hor?P.y.l:P.x.l;
    assert(z.l<z.h && u%E==0 && 0<u && u<edge && 0<z.l && z.h<edge);
    if(!hor)assert(P.x.l==P.x.h);
    W w=0;
    for(int v=0;v<11*r;v++)
        w+=W(val[u/E][v])*max<I>(0,min(z.h,(v+1)*E)-max(z.l,v*E));
    cout<<"MARK "<<i<<" "<<j<<" "<<k<<" "<<P.x.l<<" "<<P.x.h<<" "
        <<P.y.l<<" "<<P.y.h<<" "<<I(w/E)<<" "<<surplus<<endl;
}

static bool inside(Seg s,I a,I b){return s.l<=a && b<=s.h;}
static bool locate(Box b,const vector<Body>& cells,int &md){
    // The center intervals in this search are stationary.
    for(const Body& a:cells)
        if(inside(a.x,b.x.a.q,b.x.b.q) && inside(a.y,b.y.a.q,b.y.b.q)
            && inside(a.t,b.a,b.b))return true;
    Params p(b.a,b.b);
    if(check(b,threshold,md,p)>=threshold)return true;
    if(b.depth>=65 || b.b-b.a<=1)return false;
    Box c=b;c.depth++;b.depth++;
    I wx=width(b.x),wy=width(b.y),wt=(b.b-b.a)*G/D;wt+=wt/2;
    if(wt>=max(wx,wy))c.a=b.b=(b.a+b.b)/2;
    else{
        Band &a=wx>wy?b.x:b.y,&z=wx>wy?c.x:c.y;
        a.b.q=z.a.q=(a.a.q+a.b.q)/2;
    }
    return locate(b,cells,md) && locate(c,cells,md);
}
static void general(const Interior &u){
    assert(2<=u.k && u.k<5);
    int md=0;nodes=0;
    assert(locate({mesh(u.i+16),mesh(u.j+16),boundaries[u.k],boundaries[u.k+1],0},u.cells,md));
    Seg s{u.left*G/10000,u.right*G/10000},h{u.line*E,u.line*E};
    Body p{u.horizontal?s:h,u.horizontal?h:s,{0,0}};
    I n=0;
    for(auto a:u.cells){
        assert(a.x.l<=a.x.h && a.y.l<=a.y.h && 0<a.t.l && a.t.l<=a.t.h && a.t.h<=D);
        assert(solve(a,p,u.excess,1000000)==1);
        n+=work;
    }
    cout<<"CHECK "<<nodes<<" "<<n<<endl;
    report(u.i,u.j,u.k,p,u.excess);
}

static void wall(int mode){
    int i,j,k,last;
    if(mode==0){
        i=59;last=60;j=37;k=4;
        AX={2371*G/1000,2378*G/1000};AY={1678*G/1000,1683*G/1000};AT={776*D/1000,799*D/1000+1};
        point={2306*G/1000,2306*G/1000};seg={2330*G/1000,2332*G/1000};
    }else if(mode==1){
        i=last=61;j=25;k=4;
        AX={2408*G/1000,2410*G/1000};AY={1293*G/1000,1294*G/1000};AT={899*D/1000,929*D/1000+1};
        point={2820*G/1000,2820*G/1000};seg={2838*G/1000,2841*G/1000};
    }else if(mode==2){
        i=79;last=80;j=32;k=1;
        AX={2998*G/1000,3001*G/1000};AY={1503*G/1000,1513*G/1000};AT={D/64,D/20};
        point={2747*G/1000,2747*G/1000};seg={2766*G/1000,2771*G/1000};
    }else{
        i=last=86;j=32;k=1;
        AX={3196*G/1000,3204*G/1000};AY={1514*G/1000,1520*G/1000};AT={D/25,6*D/100};
        point={2862*G/1000,2862*G/1000};seg={2880*G/1000,2884*G/1000};
    }
    assert(point.u<seg.l);
    int md=0;visits=nodes=0;
    // Any unit square hitting y=1 has y-center at most 1+sqrt(2)/2 < 55/32.
    for(int sig:{-1,1})
        for(int z=4;z>=0;z--)
            for(int x=(seg.l-G*71/100)/E;x<=(seg.u+G*71/100)/E;x++)
                for(int y=16;y<55;y++){
                    Band X=mesh(x),Y=mesh(y); if(sig<0)swap(X,Y);
                    assert(proveLocal({X,Y,boundaries[z],boundaries[z+1],0},sig,md));
                }
    I n=visits;
    visits=nodes=0;
    for(int x=i;x<=last;x++)
        assert(proveLocal({mesh(x+16),mesh(j+16),boundaries[k],boundaries[k+1],0},0,md));
    cout<<"CHECK "<<visits<<" "<<n<<endl;
    for(int x=i;x<=last;x++)report(x,j,k,{{seg.l,seg.u},{G,G},{0,0}},310000);
}
int main(int argc,char **argv){
    assert(argc==2);load(argv[1]);
    assert(r==32 && K==11 && threshold==997865500 && G%10000==0);
    assert(boundaries==vector<I>({0,D/64,D/8,D/4,D/2,D}));
    for(auto &z:data114)general(z);
    for(int i=0;i<4;i++)wall(i);
    cout<<"COMPLETE"<<endl;
}
