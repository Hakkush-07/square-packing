"""Exact real tests for Twenty.Profiles and the centre and rotation replays."""
from pathlib import Path
import sys

from z3 import Abs, And, Or, Q, Reals

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six-deletions"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "side-three"))
from frames import frames, rotations
import cells
import rules
from rules import inside, prove, high, low

H = Q(1,2)


def slabs():
    e,c,s,x,y,t = Reals("e c s x y t")
    small = [e > 0, e <= Q(1,100)]
    # Use the half-angle e/200. A single gap e works for all marks.
    prove("angle",small+[t == e/200,c*(1+t*t) == 1-t*t,s*(1+t*t) == 2*t],
          And(c*c+s*s == 1,c > 0,s > 0,s <= e/100))
    dom = small+[c*c+s*s == 1,c > 0,s > 0,s <= e/100]
    d = H-e/2

    def band(x,i):
        return [x <= -H-e, x == -H, inside(x,-H+e,-e), x == 0,
                inside(x,e,H-e), x == H, x >= H+e][i+3]

    gap = [Or(x == a, Abs(x-a) >= e) for a in (-H,0,H)]
    prove("all cells",small+gap,Or([band(x,i) for i in range(-3,4)]))
    for center,outer in ((1,True),(e/2,False)):
        for i in range(-3,4):
            if not (i >= 2 if outer else -2 < i <= 2):
                prove("axial interval",small+[band(x,i)],Abs(x-center) > H)
    # Inverse rotation, then centre in world coordinates. The fifth
    # square uses a rational direction near the diagonal.
    poses = [(1,0,1,1), (c,s,3*H-(c+s)/2,-d*s), (1,0,e/2,e/2),
             (c,-s,d*s*c-2*s*s,d*s*s+2*s*c),
             (Q(21,29),Q(20,29),0,Q(1,4)), (c,-s,0,0)]
    for n,(a,b,h,k) in enumerate(poses):
        prove(f"walls {n}",dom,And(a*a+b*b == 1, 2*Abs(h)+Abs(a)+Abs(b) <= 3,
                                   2*Abs(k)+Abs(a)+Abs(b) <= 3))
        for i in range(-3,4):
            for j in range(-3,4):
                if cells.plane(i,j)[n]:
                    continue
                prove(f"test {n} cell {i},{j}",dom+[band(x,i),band(y,j)],
                      Or(Abs(a*(x-h)-b*(y-k)) > H, Abs(b*(x-h)+a*(y-k)) > H))


def centres():
    x,l,h,d,p,e,m,r,z,t = Reals("x l h d p e m r z t")
    dom = [inside(x,l,h), inside(d,Q(13,100),H),Abs(x) <= H+d]
    prove("worst endpoint",dom,Abs(x-p) <= high(p-l,h-p))
    prove("wall allowance",dom+[e >= 0,Or(h-p <= Q(13,100)-e,p >= H+e),
                                 Or(p-l <= Q(13,100)-e,p <= -H-e)],Abs(x-p) <= d-e)
    prove("sum squared", [Abs(x)<=m,Abs(z)<=r], x*x+z*z <= m*m+r*r)
    prove("subdivide", [inside(x,l,h),inside(t,l,h)], Or(inside(x,l,t),inside(x,t,h)))
    # Ordered local coordinates (z,x,y). Both chords at z=.61 use
    # heights y +/- .5. At the lower end use the ball at centre height.
    first,second = Q(586,1000), Q(172,1000)
    a = z-Q(61,100)
    strip = [inside(x,-first,-second),inside(z,Q(41,100),H+d),inside(d,Q(13,100),H)]
    prove("strip coordinates",strip,And(x+second <= 0,0 <= x+first,
          x+first-(x+second) <= Q(414,1000),Abs(a) <= high(Q(1,5),d-Q(1,10))))
    for b in [x+first,x+second]:
        prove("strip centre",strip,Or(a*a+b*b <= H*H,
              And(Abs(a) <= high(Q(1,10),d-Q(1,10)),b*b <= Q(437,1000)**2)))
    prove("straddle", [inside(t,-H,H)],And(inside(t+H,0,1),t-H == t+H-1))


def widths():
    m,n,a,b,c,s,u,v,w,d,x,y,r = Reals("m n a b c s u v w d x y r")
    # With the distinguished row Z, order columns i,j,k and sign
    # the other two rows to make a,b nonnegative. m=M_i/s, n=M_j.
    prove("floor for m",[u>=0,v>=0,u*u+v*v==1,inside(s,0,1),m==(u+v)/2-s*u*v],
          m>=Q(2071,10000))
    prove("scale", [s>=0,m==(u+v)/2-s*u*v],s*m==(s*u+s*v)/2-s*u*s*v)
    prove("upper D",[x>=1,d==high(Q(1,5),Q(9,10)-x/2)],
          d==high(Q(1,5),low(Q(2,5),Q(9,10)-x/2)))
    prove("single column",[s>=0,m>=d*b],s*m>=d*(s*b))
    prove("same column",[s>=0,m>=Q(2071,10000),inside(a,0,1)],
          2*s*m*s*a>=Q(414,1000)*(s*a)**2)
    q = Q(415,1000)
    prove("distinct columns",[s>=0,a>=0,w>=0,(m-q*a)*w+n*a>=d*v],
          s*m*w+n*s*a>=d*(s*v)+Q(414,1000)*s*a*w)
    tiny = [inside(v,0,Q(1,100)),inside(u,0,1),u*u+v*v==1,inside(s,0,1),inside(c,0,1)]
    prove("small V",tiny,And((u+v)/2-s*u*v>=Q(49,100),
          (c+s*v)/2-c*s*v>=Q(49,100)*c+s*v/2))
    prove("transverse triangle",[inside(u,0,1),c>=0,a>=0,b>=0,v>=0,
          Or(w==Abs(c*a*u+b*v),w==Abs(c*a*u-b*v))],w+c*a>=b*v)
    t = Q(49,100)
    base = [inside(a,0,1),b>=0,v>=0,c>=0,s>=0,w>=0,m>=t,n>=t*c+s*v/2,w+c*a>=b*v]
    prove("small A",base+[a<=Q(15,100),a*a+b*b==1],(m-q*a)*w+n*a>=Q(2,5)*v)
    prove("large cA",base+[c*a>=Q(82,100)*v],(m-q*a)*w+n*a>=Q(2,5)*v)
    prove("remaining c",tiny+[a>=Q(15,100),c*a<=Q(82,100)*v,c*c+s*s==1],s>=Q(998,1000))
    prove("remaining coefficient",[inside(a,0,1),b>=0,a*a+b*b==1],
          (t-q*a)*b+Q(499,1000)*a>=Q(2,5))
    prove("remaining width",base+[s>=Q(998,1000),(t-q*a)*b+Q(499,1000)*a>=Q(2,5)],
          (m-q*a)*w+n*a>=Q(2,5)*v)


if __name__ == "__main__":
    slabs()
    centres()
    frames()
    widths()
    rotations()
    print(f"PASS {rules.count} twenty-mark inequalities")
