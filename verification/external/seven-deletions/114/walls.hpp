// Local compensation on y=1. Used after core.hpp.

struct Iv {
    I l,u;
    I hi() const {return max(-l,u);}
    I lo() const {return max<I>({l,-u,0});}
    Iv operator-(Iv b)const{return {l-b.u,u-b.l};}
    Iv operator+(Iv b)const{return {l+b.l,u+b.u};}
    Iv operator*(Iv b)const{
        I p=l*b.l,q=l*b.u,r=u*b.l,s=u*b.u;
        return {min({p,q,r,s}),max({p,q,r,s})};
    }
    Iv operator*(I c)const{assert(c>0);return {l*c,u*c};}
    bool has(Iv b)const{return l<=b.l&&b.u<=u;}
};
static const Iv line{G,G};
static Iv AX,AY,AT,point,seg;

static I normLo(I a){return sqroot(M+I(W(M)*a*a/(D*D)));}

// Test strict overlap throughout the product of the two placement boxes.
// For slopes a and t, twice the required separation on either unnormalized
// edge normal of the first tile is sqrt(1+a^2)+(1+at+|a-t|)/sqrt(1+t^2).
// The inscribed disk also gives sqrt(1+a^2) for the second summand.
static bool overlap(Iv dx,Iv dy,Iv a,Iv t){
    for(int i=0;i<2;i++){
        I m=normLo(a.lo()),n=normLo(t.hi())+1;
        I z=m+max(m,I(W(M)*(D*D+(a*t).l+D*(a-t).lo())/(W(D)*D*n)));
        if(2*max((dx*D+dy*a).hi(),(dy*D-dx*a).hi())>=z*D)return false;
        swap(a,t);
    }
    return true;
}

// Any deficient A must have the stated position and slope, contain
// (point,1), and miss the whole segment (seg,1) to its right.
static bool localized(Iv X,Iv Y,Iv t,const Params &p){
    if(!AX.has(X)||!AY.has(Y)||!AT.has(t))return false;
    Iv v=line-Y, u=point-X;
    if(2*max((u*D+v*t).hi(),(v*D-u*t).hi())>=p.s[0]*D)return false;
    return 2*(v*D-(seg-X)*t).u < -(p.s[1]+1)*D;
}

// Any distinct B hitting the segment cannot cover the first point or
// overlap A. The center coordinates here are in physical order.
static bool excluded(Iv X,Iv Y,Iv t,const Params &p,int sign){
    Iv v=line-Y,u=seg-X,w=point-X;
    I L=p.s[0]*D,U=(p.s[1]+1)*D;
    if(2*max((u*D+v*t).lo(),(v*D-u*t).lo())>U)return true;
    // Moving left to point decreases u+tv. It increases v-tu for t>0
    // and decreases it for t<0. Thus only two bounds need checking.
    if(2*(w*D+v*t).l>=-L &&
       (sign>0?2*(v*D-w*t).u<=L:2*(v*D-w*t).l>=-L))return true;
    // If t>=0 and Y<=1, the left end at y=1 is at most X-(1-t)/2.
    // For the second normal this follows from
    // s/2+Y-1 >= (s+1/s)/2-1+t/(2s) >= t(1-t)/2.
    if(sign>0 && Y.u<=G && 2*(X.u-point.l)*D<=G*(D-t.u))return true;
    return overlap(X-AX,Y-AY,AT,t);
}

// sign=0 checks A. Other signs check B with the indicated signed slope.
// All center intervals are stationary. Negative slopes are transposed
// for the field bound but not for the containment or intersection tests.
static I visits;
static bool proveLocal(Box b,int sign,int &md){
    ++visits;
    Params p(b.a,b.b);
    Iv X{b.x.a.q,b.x.b.q},Y{b.y.a.q,b.y.b.q},t{b.a,b.b};
    if(sign<0){swap(X,Y);t={-b.b,-b.a};}
    if(X.u<p.r[0]||Y.u<p.r[0])return true;
    if(sign?excluded(X,Y,t,p,sign):localized(X,Y,t,p))return true;
    I T=threshold+(sign?310000:0);
    // Intersect the field test with the same affine wall bound as in core.cpp.
    Box w=b;
    if(sign && b.b<=D/8){
        auto &y=sign>0?w.y:w.x;
        if(y.a.q==H){
            I s=p.s[1]+1;
            I cut=I(W(G)*G*(G+s-cdiv(b.b*G,D))/(2*s*(G+s)));
            if((y.b.q-H)*D>=cut*b.b)y.a.z=cut;
        }
    }
    if(check(w,T,md,p)>=T)return true;
    if(b.depth>=65 || b.b-b.a<=1){cerr<<"FAIL "<<sign<<" "<<X.l*1./G<<" "<<Y.l*1./G<<" "<<b.a<<endl;return false;}
    Box c=b; b.depth++;c.depth++;
    I wx=b.x.b.q-b.x.a.q,wy=b.y.b.q-b.y.a.q,wt=(b.b-b.a)*G/D;
    if(b.a>=D/64)wt+=wt/2;
    if(wt>=max(wx,wy))c.a=b.b=(b.a+b.b)/2;
    else {
        Band &a=wx>wy?b.x:b.y,&z=wx>wy?c.x:c.y;
        a.b.q=z.a.q=(a.a.q+a.b.q)/2;
    }
    return proveLocal(b,sign,md)&&proveLocal(c,sign,md);
}
static Band mesh(int i){return {{i*E,0},{(i+1)*E,0}};}
