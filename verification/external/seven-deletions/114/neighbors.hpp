
// Closed intervals in length ticks (G) or signed slope ticks (D).
struct Seg{I l,h;};
struct Body{Seg x,y,t;};
Seg neg(Seg a){return {-a.h,-a.l};}
Seg sub(Seg a,Seg b){return {a.l-b.h,a.h-b.l};}
I hi(Seg a){return max(-a.l,a.h);}
I lo(Seg a){return max<I>({0,a.l,-a.h});}
I nrm(I a){return sqroot(M+I(W(M)*a*a/(D*D)));}
I dotmax(Seg x,Seg y,Seg a){
    return D*x.h + max({a.l*y.l,a.l*y.h,a.h*y.l,a.h*y.h});
}
I upper(Seg x,Seg y,Seg a){
   return max({dotmax(x,y,a),dotmax(neg(x),neg(y),a),dotmax(y,neg(x),a),dotmax(neg(y),x,a)});
}
bool outside(Body b, Body p){
    Seg x=sub(b.x,p.x), y=sub(b.y,p.y);
    I d=min({dotmax(x,y,b.t),dotmax(neg(x),neg(y),b.t),dotmax(y,neg(x),b.t),dotmax(neg(y),x,b.t)});
    return -2*d>D*(nrm(hi(b.t))+1);
}
// Strict overlap by testing the two pairs of edge directions.
bool overlap(Body a, Body b) {
    Seg x=sub(a.x,b.x),y=sub(a.y,b.y);
    Seg t=a.t,s=b.t;
    for(int j=0;j<2;j++,swap(t,s)){
      I p=nrm(lo(t)),q=nrm(hi(s))+1;
      I z=D*D+min({t.l*s.l,t.h*s.l,t.l*s.h,t.h*s.h})+D*lo(sub(t,s));
      assert(z>=0);
      I u=p+max<I>(p,I(W(z)*M/(W(D)*D*q)));
      if(2*upper(x,y,t)>=D*u)return false;
    }
    return true;
}
static Body bad,probe,failed;
static I work,checks,limit;
static bool neighbour(Box b,I T){
    ++work;
    Params p(b.a,b.b);
    Range rx(b.x,p),ry(b.y,p);
    Body q{{max(rx.lo,p.r[0]),min(rx.hi,edge-p.r[0])},{max(ry.lo,p.r[0]),min(ry.hi,edge-p.r[0])},{b.a,b.b}};
    if(q.x.h<q.x.l||q.y.h<q.y.l||outside(q,probe)||overlap(bad,q))return true;
    if(b.b-b.a<=D/16 && q.x.h-q.x.l<=G/16 && q.y.h-q.y.l<=G/16){
       int md=0;
       checks++;
       if(check(b,T,md,p)>=T)return true;
    }
    if(b.depth>74 || work>limit || b.b-b.a<=1) {failed=q;return false;}
    I wx=width(b.x),wy=width(b.y),wt=(b.b-b.a)*G/D;
    if(b.a>=D/64)wt+=wt/2;
    Box c=b;c.depth++;b.depth++;
    if(wt>=max(wx,wy)){b.b=c.a=(b.a+b.b)/2;}
    else{
        Band &a=wx>wy?b.x:b.y,&z=wx>wy?c.x:c.y;
        Axis mid={(a.a.q+a.b.q)/2,(a.a.z+a.b.z)/2};a.b=z.a=mid;
    }
    return neighbour(b,T)&&neighbour(c,T);
}
static bool checkside(I T){
    I xlo=max(H,probe.x.l-3*G/4),xhi=min(edge-H,probe.x.h+3*G/4);
    I ylo=max(H,probe.y.l-3*G/4),yhi=min(edge-H,probe.y.h+3*G/4);
    for(int k=4;k>=0;k--) {
        I a=boundaries[k],b=boundaries[k+1];
        Band X{{xlo,0},{xhi,0}},Y{{ylo,0},{yhi,0}};
        if(k>=2) {
            if(!neighbour({X,Y,a,b,0},T))return false;
            continue;
        }
        for(int i=xlo/E;i*E<=xhi;i++)for(int j=ylo/E;j*E<=yhi;j++){
            I x=i*E,y=j*E;
            Body q{{x,x+E},{y,y+E},{a,b}};
            if(outside(q,probe)||overlap(bad,q))continue;
            auto pieces=[&](I z){
                if(k==1)return vector<Band>{{{z,0},{z+E,0}}};
                return vector<Band>{{{z,0},{z,H}},{{z,H},{z+E,-H}},{{z+E,-H},{z+E,0}}};
            };
            for(auto u:pieces(x))for(auto v:pieces(y))if(!neighbour({u,v,a,b,0},T))return false;
        }
    }
    return true;
}
static Body transpose(Body a){return {a.y,a.x,neg(a.t)};}
static int solve(Body A,Body P,I delta,I lim){
    work=checks=0;limit=lim;failed={};
    if(!outside(A,P))return -1;
    bad=A;probe=P;
    if(!checkside(threshold+delta))return 0;
    bad=transpose(A);probe=transpose(P);
    if(!checkside(threshold+delta)){failed=transpose(failed);return 0;}
    return 1;
}
