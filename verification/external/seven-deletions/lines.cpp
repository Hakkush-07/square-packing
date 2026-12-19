// Geometric checker for seven deletions on a symmetric nonuniform mesh. Adapted from the refit.cpp
// of Joost de Winter under MIT, and the earlier seven-deletion checker.
// Nonuniform mesh, adjustable local lower bounds and line mass accounting are described
// in the proof. The program only uses integer arithmetic.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <limits>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>

#include <string>
#include <vector>
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr I G = 997920000, H = G / 2, M = G * G, D = 1 << 24;
static I r,E,threshold,massCeil,K,full,cut1;
constexpr int MAX=1320;
static I pos[MAX+1], edge;
static vector<I> cuts;

struct Line {
    I l, r, w;
};
struct Axis {
    I q, z;
}; // value (q+z*t)/G
struct Band {
    Axis a, b;
};
struct Box {
    Band x, y;
    I a, b;
    int depth;
};
struct Atom {
    W v[8];
};
static vector<Line> lines[MAX+1];
static I val[MAX+1][MAX];

static I fdiv(W n, I d) {
    assert(d > 0);
    return I(n < 0 ? -((-n + d - 1) / d) : n / d);
}
static I cdiv(W n, I d) { return -fdiv(-n, d); }
static I sqroot(I n) {
    I l = G, h = 2*G;
    while (h-l>1) {
        I m=(l+h)/2;
        if(m*m<=n) l=m;
        else h=m;
    }
    assert(l*l<=n && (l+1)*(l+1)>n);
    return l;
}
static I down(I n) { return n >= 0 ? n / D : -((-n + D - 1) / D); }
static I low(Axis x, I t) { return x.q + down(x.z * t); }
static I high(Axis x, I t) { return x.q - down(-x.z * t); }
static Axis neg(Axis x) { return {-x.q, -x.z}; }
// Endpoints of the tilt t=tan(theta), in units 1/D. Output lengths use 1/G.
// s, w, f, r round down, R rounds up. f is the tangent under 1/t.
struct Params {
    I t[2], s[2], w[2], f[2], r[2], R[2], delta;
    Params(I a, I b) : t{a, b}, delta(b - a) {
        for (int i = 0; i < 2; ++i) {
            I j = t[i];
            s[i] = sqroot(M + I((W(M) * j * j) >> 48));
            w[i] = I(W(G) * G * j / (2 * D * (G + s[i] + 1)));
            f[i] = a == 0 ? I((W(2 * b - j) * G * D) / (b * b))
                          : I((W(4) * G * D * t[1 - i]) / ((a + b) * (a + b)));
            r[i] = I((W(G) * G * (D + j)) / (2 * D * (s[i] + 1)));
            R[i] = cdiv(W(G) * G * (D + j), 2 * D * s[i]);
        }
    }
};
// Affine lower bound for the signed right endpoint relative to the center.
// At either tilt endpoint i, take the smaller of the two lower affine cut values.
static I right(const Params &p, Axis y, I h, int i) {
    I t = p.t[i], z = H + h - y.q;
    I A = p.s[i] / 2 + down((low(y, t) - h) * t) -
          I((W(max<I>(y.z + G / 4, 0)) * p.delta * p.delta + (W(1) << 50) - 1) >> 50);
    assert(z >= 0 || p.t[0] > 0);
    I B = p.w[i] - y.z + (z >= 0 ? I(W(z) * p.f[i] / G) : fdiv(z * D, t));
    return min(A, B);
}
// Entries are scaled by G times the mass threshold. One signed term per subset, counted at
// all eight vertices or dropped at all eight. Dropping nonnegative true mass is safe.
struct Sums {
    W total[8] = {};
    vector<Atom> maybe;
    void put(const Atom &a) {
        bool pos = false, neg = false;
        for (int k = 0; k < 8; k++) {
            pos |= a.v[k] > 0;
            neg |= a.v[k] < 0;
        }
        if (!neg) {
            for (int k = 0; k < 8; k++)
                total[k] += a.v[k];
        } else if (pos)
            maybe.push_back(a);
    }
    W lower(W target) {
        W m = *min_element(total, total + 8);
        while (m < target && !maybe.empty()) {
            int k = min_element(total, total + 8) - total;
            int at = -1;
            for (int j = 0; j < int(maybe.size()); j++) {
                auto &e = maybe[j];
                if (total[k] + e.v[k] <= m)
                    continue;
                W a = total[0] + e.v[0];
                for (int l = 1; l < 8; l++)
                    a = min(a, total[l] + e.v[l]);
                if (a > m) {
                    m = a;
                    at = j;
                }
            }
            if (at < 0)
                break;
            for (int k = 0; k < 8; k++)
                total[k] += maybe[at].v[k];
            maybe[at] = maybe.back();
            maybe.pop_back();
        }
        return m;
    }
};
struct Range {
    Axis a[2];
    I lo, hi;
    Range(Band b, const Params &p) : a{b.a, b.b} {
        lo = min(low(b.a, p.t[0]), low(b.a, p.t[1]));
        hi = max(high(b.b, p.t[0]), high(b.b, p.t[1]));
    }
};
// u is a lower estimate of the upper endpoint and v an upper estimate of
// the lower endpoint. Preserve reversed chords as signed terms.
struct Chord {
    I u[8], v[8], umax, vmin;
    bool build(const Params &p, const Range &x, const Range &y, I h, bool vert) {
        if (!p.t[0] && (max(y.a[0].q, y.a[1].q) > h + H || min(y.a[0].q, y.a[1].q) < h - H))
            return false;
        umax = -G * 100;
        vmin = G * 100;
        bool any = false;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++) {
                Axis Y = y.a[j];
                I a = right(p, Y, h, i), b = right(p, neg(Y), -h, i);
                if (vert)
                    swap(a, b);
                for (int k = 0; k < 2; k++) {
                    int m = i * 4 + (vert ? 2 * j + k : 2 * k + j);
                    u[m] = low(x.a[k], p.t[i]) + a;
                    v[m] = high(x.a[k], p.t[i]) - b;
                    umax = max(umax, u[m]);
                    vmin = min(vmin, v[m]);
                    any |= u[m] > v[m];
                }
            }
        return any;
    }
};
static void scan(Sums &sum, const Params &p, const Range &x, const Range &y, bool vert) {
    int lo=lower_bound(pos,pos+full+1,y.lo-p.R[1])-pos;
    int hi=upper_bound(pos,pos+full+1,y.hi+p.R[1])-pos-1;
    for (int h = lo; h <= hi; h++) {
        if (lines[h].empty())
            continue;
        Chord c{};
        if (!c.build(p, x, y, pos[h], vert))
            continue;
        for (auto r : lines[h]) {
            if (r.l >= c.umax)
                break;
            if (r.r <= c.vmin)
                continue;
            Atom a;
            for (int k = 0; k < 8; k++)
                a.v[k] = W(min(r.r, c.u[k]) - max(r.l, c.v[k])) * r.w;
            sum.put(a);
        }
    }
}
static thread_local I nodes,fee,XX,YY,TT;
static I check(const Box &b, I T, int &maxd) {
    nodes++;
    maxd = max(maxd, b.depth);
    Params p(b.a, b.b);
    Range x(b.x, p), y(b.y, p);
    for (Band u : {b.x, b.y})
        for (I t : {b.a, b.b})
            assert((u.b.q - u.a.q) * D + (u.b.z - u.a.z) * t >= 0);
    if (x.hi < p.r[0] || y.hi < p.r[0])
        return T;
    Sums sums;
    scan(sums, p, x, y, false);
    scan(sums, p, y, x, true);
    W m = sums.lower(W(T) * G);
    assert(m >= 0 && m < W(1000) * M);
    return I(m / G);
}
static I width(Band b) { return b.b.q - b.a.q + abs(b.b.z - b.a.z) / 8; }
static bool prove(Box b, I T, I &lb, int &md) {
    if (b.b <= cut1) {
        Params par(b.a, b.b);
        I s = par.s[1] + 1;
        I cut = I(W(G) * G * (G + s - cdiv(b.b * G, D)) / (2 * s * (G + s)));
        for (Band *r : {&b.x, &b.y}) {
            if (r->a.q == H)
                r->a.z = max(r->a.z, cut);
            if (r->a.q == r->b.q && r->a.z > r->b.z)
                return true;
        }
    } else {
        Params p(b.a, b.b);
        if (K>=11) {
        I s0=p.s[1]+1;
        I zz=I(W(G)*G*(G+s0-cdiv(b.b*G,D))/(2*s0*(G+s0)));
        for (Band *r : {&b.x, &b.y}) {
            if (r->a.q == H && r->b.q == H){
                r->a.z=max(r->a.z,zz);
                if (r->a.z>r->b.z)return true;
            }
        }
        }
        for (Band *r : {&b.x, &b.y}) {
            if (!r->a.z && !r->b.z) {
                r->a.q = max(r->a.q, p.r[0]);
                if (r->a.q > r->b.q)
                    return true;
            }
        }
    }
    T=min(T,fee);
    Box inner=b;
    if (K>=11 && b.a>=cut1){
        Params par(b.a,b.b);
        I s=par.s[1]+1;
        I cut=I(W(G)*G*(G+s-cdiv(b.b*G,D))/(2*s*(G+s)));
        for(Band *r:{&inner.x,&inner.y}){
            if(r->a.z==0 && r->b.z==0 && (r->a.q-H)*D<=cut*b.a && (r->b.q-H)*D>=cut*b.b)
                r->a={H,cut};
        }
    }
    I m = check(inner, T, md);
    if (m >= T) {
        lb = min(lb, m);
        return true;
    }
    // Record a weaker certified lower bound for this whole root. Every
    // box already proved in it attained a target at least this large.
    if (b.depth>=65 || nodes>(K==8?2000000:K<11?1500000:3500000) || b.b-b.a<=1) {
        fee=max<I>(0,m-max<I>(K==8?3500:24000+(threshold-T)/3,(T-m)/6));
        I tt=(b.a+b.b)/2; TT=tt;
        XX=(low(b.x.a,tt)+high(b.x.b,tt))/2;
        YY=(low(b.y.a,tt)+high(b.y.b,tt))/2;
        return true;
    }
    Box c = b;
    b.depth++;
    c.depth++;
    I wx = width(b.x), wy = width(b.y);
    I wt = (b.b - b.a) * G / D;
    if (K<11 && b.a>=cut1)wt += wt * D / (4 * b.a);
    if (K>=11 && b.a >= cut1){
        auto size=[&](Band w){return (w.b.q-w.a.q)+ (w.b.z-w.a.z)*(w.b.z>w.a.z?b.b:b.a)/D;};
        wx=size(b.x);wy=size(b.y);
        wt += wt / 2;
    }
    if (wt >= max(wx, wy)) {
        c.a = b.b = (b.a + b.b) / 2;
    } else {
        Band &a = wx > wy ? b.x : b.y, &z = wx > wy ? c.x : c.y;
        Axis mid = {(a.a.q + a.b.q) / 2, (a.a.z + a.b.z) / 2};
        a.b = z.a = mid;
    }
    return prove(b, T, lb, md) && prove(c, T, lb, md);
}
static vector<Band> bands(int i, bool small) {
    I x=cuts[i],y=cuts[i+1];
    if(!small)return {{{x,0},{y,0}}};
    I v=H;
    return {{{x,0},{x,v}},{{x,v},{y,-v}},{{y,-v},{y,0}}};
}
static bool root(int x, int y, int k, I T, I &lb, int &md) {
    if (K>=11 && k==1) {
        for(I a=cut1;a<D/8;a*=2){
            auto seg = [&](int j)->vector<Band>{
                I l=cuts[j],u=cuts[j+1],w=u-l;
                if(w*D<=a*G) return {{{l,0},{u,0}}};
                I vel=min(H,(w*D-1)/(4*a));
                return {{{l,0},{l,vel}},{{l,vel},{u,-vel}},{{u,-vel},{u,0}}};
            };
            for(auto X:seg(x))for(auto Y:seg(y))
                if(!prove({X,Y,a,a*2,0},T,lb,md))return false;
        }
        return true;
    }
    static const I t[] = {0, cut1, D / 8, D / 4, D / 2, D};
    for (auto X : bands(x, k == 0))
        for (auto Y : bands(y, k == 0)) {
            if (!prove({X, Y, t[k], t[k + 1], 0}, T, lb, md))
                return false;
        }
    return true;
}
// Factor a row into overlapping constant segments with nonnegative weights.
static void add(int i, int a, int b, I base) {
    if (a >= b)
        return;
    int j = int(min_element(val[i] + a, val[i] + b) - val[i]);
    I v = val[i][j];
    if (v > base)
        lines[i].push_back({pos[a], pos[b], v - base});
    add(i, a, j, v);
    add(i, j + 1, b, v);
}

static void load(const char *file) {
    ifstream f(file);
    assert(f>>K>>r>>full>>edge>>threshold);
    assert(K>=7 && K<=12 && full>=2 && full<=MAX && full%2==0);
    assert(0<threshold && threshold<=G && edge%2==0 && (K-1)*G<edge && edge<=K*G);
    const int c=full/2,m=2*c;
    for(int i=0;i<=m;i++){
        assert(f>>pos[i]);
        assert(0<=pos[i] && pos[i]<=edge);
        if(i)assert(pos[i]>pos[i-1]);
        if(i>=c)assert(pos[i]+pos[m-i]==edge);
        for(I p:{pos[i]+H,pos[i]-H})if(p>=H && p<=edge/2)cuts.push_back(p);
    }
    assert(pos[0]==0 && pos[m]==edge);
    cuts.push_back(edge/2);
    sort(cuts.begin(),cuts.end());cuts.erase(unique(cuts.begin(),cuts.end()),cuts.end());
    assert(cuts.front()==H && cuts.back()==edge/2);
    cut1=D/32;
    for(int i=1;i<cuts.size();i++)
        while((cuts[i]-cuts[i-1])*D<=cut1*G){cut1/=2;assert(cut1>1);}
    for(int i=1;i<=c;i++)for(int j=0;j<c;j++){
        I v;assert(f>>v);assert(v>=0 && v<=100*G);
        val[i][j]=val[m-i][j]=val[i][m-1-j]=val[m-i][m-1-j]=v;
    }
    string extra;assert(!(f>>extra));
    W total=0;
    for(int i=0;i<=m;i++){
        add(i,0,m,0);
        sort(lines[i].begin(),lines[i].end(),[](auto a,auto b){return a.l<b.l;});
        I restored[MAX]={};
        for(auto u:lines[i]){
            int l=lower_bound(pos,pos+m+1,u.l)-pos;
            int h=lower_bound(pos,pos+m+1,u.r)-pos;
            assert(h<=m && pos[l]==u.l && pos[h]==u.r);
            for(int j=l;j<h;++j)restored[j]+=u.w;
        }
        for(int j=0;j<m;j++){
            assert(restored[j]==val[i][j]);
            total+=2*W(restored[j])*(pos[j+1]-pos[j]);
        }
    }
    assert(total<W(K*K-7)*G*threshold);
    massCeil=cdiv(total,G);
    cout<<"integer slack "<<((K*K-7)*threshold-cdiv(total,G))<<endl;
    cout<<"TABLE "<<r<<" side "<<edge<<" scale "<<G<<" cost "<<cdiv(total,G)<<endl;
}
static W part(I x,int j){
    W z=0;
    int a=lower_bound(pos,pos+full+1,cuts[j+1]-H)-pos;
    for(int h=a;h<=full && pos[h]<=cuts[j]+H;h++){
        for(auto u:lines[h]){
            if(u.l>=x+H)break;
            z+=W(u.w)*max<I>(0,min(u.r,x+H)-max(u.l,x-H));
        }
    }
    return z;
}
static I axis(int i,int j){
    return (min(part(cuts[i],j),part(cuts[i+1],j))+
            min(part(cuts[j],i),part(cuts[j+1],i)))/G;
}

int main(int argc,char**argv) {
    assert(argc==2);
    load(argv[1]);
    const int n=int(cuts.size())-1;
    assert(n>0 && n<=MAX*2);
    I cases=0,work=0,md=0,debt=0;
    #pragma omp parallel for schedule(dynamic,9) reduction(+:cases,work,debt) reduction(max:md)
    for(int l=0;l<6*n*n;l++){
        int a=l/(n*6),b=(l/6)%n,k=l%6;
        I lb=threshold;nodes=0;fee=threshold;int depth=0;
        if(k==5){
            fee=min(threshold,axis(a,b));XX=cuts[a];YY=cuts[b];TT=0;
        }else {
            bool ok=root(a,b,k,threshold,lb,depth);assert(ok);
        }
        cases++;md=max(md,I(depth));work+=nodes;
        assert(0<=fee && fee<=threshold);
        if(fee<threshold){
          #pragma omp critical
          cout<<"PAY "<<a<<" "<<b<<" "<<k<<" "<<threshold-fee<<" "<<XX<<" "<<YY<<" "<<TT<<endl;
          debt+=threshold-fee;
        }
    }
    assert(cases==6*n*n);
    cout<<"DONE "<<n<<" roots "<<cases<<" nodes "<<work<<" depth "<<md<<" target "<<threshold<<" loose "<<debt<<endl;
}
