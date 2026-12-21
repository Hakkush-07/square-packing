"""Exact real-arithmetic steps in the motion and cross-edge proofs.

The short direction cosines are p,q. Use z=-H, so w+H is height relative
to the centre. Every check ranges over reals, including endpoint heights.
See motion.md and cross.md for the correspondence with the oriented columns.
"""
from pathlib import Path
import sys

from z3 import Abs, And, Or, Q, Reals, RealVal

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six-deletions"))
import rules
from rules import high, inside, prove


def D(n):
    return RealVal(str(n))


P,p,q,r,t,A,B,C,a,b,u,v,H,x,y,w,h,k,L,T,M,N,F,G = Reals(
    "P p q r t A B C a b u v H x y w h k L T M N F G")
small = [inside(P,0,D(".05"))]
normal = small + [inside(C,D(".997"),1), 1-C<=D("1.002")*P*P]
matrix = normal + [Abs(p)<=P,Abs(q)<=P,Abs(r)<=D("1.415")*P,Abs(t)<=D("1.415")*P]
half = Q(1,2)


def sides():
    prove("largest pair",small+[C>0,1-C*C<=2*P*P,C<=1],
          And(C>=D(".997"),1-C<=D("1.002")*P*P))
    prove("transverse",small+[r*r+t*t<=2*P*P],
          And(Abs(r)+Abs(t)<=2*P,Abs(r)<=D("1.415")*P))
    prove("order and sign",small+[A>=0,A>=Abs(a),A*A+a*a<=1,A*A+a*a>=1-2*P*P,
          B>=0,B*B+a*a>=1-P*P],
          And(A>=D(".70"),Abs(a)<=D(".71"),B>=D(".70")))
    prove("row loss",small+[inside(B,D(".70"),1),Abs(b)<=D(".71"),
          1-B*B<=b*b+2*P*P],1-B<=D(".42")*Abs(b)+D("1.18")*P*P)
    side = small+[Abs(b)<=D(".71"),B>=D(".70"),1-B<=D(".42")*Abs(b)+D("1.18")*P*P,
                  v>=-D(".13"),2*v<=2-B-Abs(b)-Abs(t),Abs(t)<=D("1.415")*P]
    prove("wall",side,v<=half-D(".29")*Abs(b)+D(".6")*P*P)
    prove("upper side b positive",[A>=0,b>=0,A*A+b*b<=1],D(".29")*(A+b)+D(".055")<half)
    prove("upper side b negative",small+[inside(b,0,D(".71")),2*A<=2-b*b,
          v<=half-D(".29")*b+D(".6")*P*P],D(".29")*A+b*v+D(".055")<half)
    prove("axial term",matrix+[inside(H,-half,half),inside(w,-half,D(".6"))],
          Abs(p*(w+H))<=D(".055"))
    prove("wall product", [A>=0,2*u<=2-A-Abs(a)-Abs(r)],
          A*u<=half-A*(Abs(a)+Abs(r))/2)
    prove("orthogonality loss",[A>=0,B>=0,C>=0,A*a+B*b==-p*q,A*r+b*t==C*p],
          A*(Abs(a)+Abs(r))>=B*Abs(b)-Abs(p*q)+C*Abs(p)-Abs(b*t))
    E = b*(v-y)-B*Abs(b)/2+Abs(b*t)/2
    prove("positive b",side+[b>=0],E<=b*(D("1.18")*P*P-D(".08")*b-y))
    prove("quadratic maximum",[P>=0,b>=0,y>=0],
          b*(D("1.18")*P*P-D(".08")*b-y)<=D("4.36")*P**4)
    prove("negative b",side+[b<=0],E<=Abs(b)*(D(".13")+y-D(".35")+D(".036")))
    prove("coarse side",normal+[Abs(p)<=P,Abs(q)<=P,F<=D("4.36")*P**4],
          F+Abs(p*q)/2+(1-C)*Abs(p)/2<=D(".54")*P*P)
    for lo,penalty in [(D(".08"),D(".075")),(D(".02"),D(".017"))]:
        prove("sharper side",side+[inside(y,lo,D(".1"))],E<=-penalty*Abs(b))
    prove("combine side",[A*u<=half-A*(Abs(a)+Abs(r))/2,
          A*(Abs(a)+Abs(r))>=B*Abs(b)-Abs(p*q)+C*Abs(p)-Abs(b*t)],
          A*(u-x)+b*(v-y)+p*(w+H)-half<=-A*x+E+Abs(p*q)/2-C*Abs(p)/2+p*(w+H))


def locate():
    # The shifted mark and the bottom point over the same location,
    # followed by U. A violation in the third projection must have the
    # sign of the displacement from centre height.
    prove("outer side",matrix+[inside(w,-half,D(".6")),inside(H,-half,half),
          A>=D(".7"),x>=D(".08")],-A*x+D(".54")*P*P+p*(w+H)-Abs(p)/2<0)
    prove("bottom height",matrix+[Abs(r)+Abs(t)<=2*P,
          inside(u,-D(".1"),half),inside(v,-D(".1"),half),
          C*H<r*(u-D(".1"))+t*(v-D(".1"))-(1-C)/2],H<=D(".803")*P)
    prove("top height",matrix+[C*H>-P,H<=D(".803")*P],And(P>0,H>=-D("1.01")*P))
    prove("first side violation",matrix+[H<=half,H>=-half,
          0<Abs(p*q)/2-C*Abs(p)/2+p*(half+H)],And(p>0,P>0,H>=-D(".53")*P))
    prove("variable bottom",matrix+[Abs(H)<=D("1.01")*P,A>=D(".7"),x>=3*P*P,P>0],
          -A*x+D(".54")*P*P+p*(-half+H)-Abs(p)/2<0)
    prove("bottom projection",matrix+[Abs(r)+Abs(t)<=2*P,2*(1-C)>=P*P,
          r*x>=D(".16")*high(r,0)-3*P*P*Abs(r),t*y>=D(".16")*high(t,0)-3*P*P*Abs(t),
          T>1-C+r*x+t*y],T>D(".2")*P*P+D(".16")*(high(r,0)+high(t,0)))
    prove("top accepts U",[inside(h,0,D(".1")),inside(k,0,D(".1"))],
          r*h+t*k<=D(".16")*(high(r,0)+high(t,0)))
    prove("coefficient",normal+[Abs(q)<=P,H<=D(".803")*P],
          H+Abs(q)/2+(1-C)/2<=D("1.33")*P)
    prove("first loss",small+[inside(p,0,P),h>=0,A>=D(".7"),
          A*h+D(".075")*Abs(b)<D("1.33")*P*p],Abs(b)<=18*P*p)
    prove("first refine",matrix+[p>0,inside(A,D(".7"),1),A*A+b*b+p*p==1,A*r==C*p-b*t,
          Abs(b)<=18*P*p],And(A>D(".997"),r>D(".93")*p))
    prove("height h",small+[inside(p,0,P),A>=D(".997"),h>=0,A*h<D("1.33")*P*p,
          k==D(".08")+h/5],And(h<D("1.34")*P*p,k<D(".081")))
    prove("top accepts V",normal+[p>0,r>D(".93")*p,k<=D(".081"),h<=D("1.34")*P*p],
          k*r+C*h<D(".16")*r)
    prove("second coefficient",matrix+[H<=D(".803")*P,h<=D("1.34")*P*p],
          H+h+Abs(p)/2+(1-C)/2<=D("1.4")*P)
    prove("second violation",matrix+[inside(H,-D(".803")*P,D(".803")*P),
          inside(h,0,D("1.34")*P*p),D(".075")*Abs(a)<Abs(p*q)/2-C*Abs(q)/2+q*(half+h+H)],
          And(q>0,Abs(a)<=19*P*q))
    prove("second refine",matrix+[q>0,inside(B,D(".7"),1),B*B+a*a+q*q==1,B*t==C*q-a*r,
          Abs(a)<=19*P*q],And(B>D(".997"),t>D(".92")*q))


def motion():
    # Now p,q,r,t > 0. L denotes H+(1-C)/2. The same column
    # inequality applies to V by exchanging the two transverse axes.
    base = normal+[inside(p,0,P),inside(q,0,P),inside(H,-D(".803")*P,D(".803")*P),
                   inside(h,0,D("1.34")*P*P),L==H+(1-C)/2]
    prove("height error",base,And(L+h<=D(".9")*P,H+h<=D(".87")*P))
    prove("both centres",base+[inside(A,D(".997"),1),Abs(b)<=19*P*P,
          Abs(v-k)<=D(".42"),A*u+b*(v-k)+p*(half+h+H)>half],u>D(".45"))
    prove("margin loss",[A>=0,r>=0,2*u<=2-A-Abs(a)-r,A*r==C*p-b*t],
          A*u+b*(v-k)+p*(w+H)-half<=p*(H+(1-C)/2+w-half)-A*Abs(a)/2+b*(v-k+t/2))
    prove("negative off-diagonal",small+[b<=0,t>=0,v>=D(".45"),k<=D(".081"),A>=0,
          A*Abs(a)/2-b*(v-k+t/2)<D(".9")*P*P],Abs(b)<=D("2.5")*P*P)
    prove("all off-diagonals",small+[inside(A,D(".997"),1),inside(B,D(".997"),1),
          a>=-D("2.5")*P*P,b>=-D("2.5")*P*P,A*a+B*b<=0],Abs(a)<=D("2.6")*P*P)
    prove("diagonal loss",small+[A>=D(".997"),Abs(b)<=D("2.6")*P*P,
          1-A*A<=b*b+P*P],1-A<=D(".51")*P*P)
    prove("column error",base+[inside(A,D(".997"),1),1-A<=D(".51")*P*P,
          Abs(b)<=D("2.6")*P*P,Abs(t)<=D("1.415")*P,A*r==C*p-b*t],Abs(r-p)<=6*P**3)
    prove("far bottom sides",base+[inside(A,D(".997"),1),Abs(b)<=D("2.6")*P*P,
          inside(u,D(".45"),half),inside(v,D(".45"),half)],
          Abs(A*(u-D(".275"))+b*(v-D(".275"))+p*(H-half))<=half)
    prove("bottom rearrangement",[L==H+(1-C)/2,
          C*H<r*(u-x)+t*(v-y)-(1-C)/2],
          C*L<r*(u-x)+t*(v-y)-(1-C)**2/2)
    prove("margin to height",small+[r>=0,t>=0,r+t<=2*P,2*u<=1-r+D(".51")*P*P,
          2*v<=1-t+D(".51")*P*P],
          (u-D(".275"))*r+(v-D(".275"))*t<=D(".225")*(r+t)-(r*r+t*t)/2+D(".51")*P**3)
    prove("height error sign",small, D(".51")*P**3<=P*P/2)
    prove("height cap",normal+[C*L<D(".45")*P],L<D(".452")*P)
    prove("height sharpen",normal+[L<D(".452")*P,r+t<=p+q+12*P**3,
          C*L<D(".225")*(r+t)-P*P/2+D(".51")*P**3], L<D(".225")*(p+q)-D(".30")*P*P)
    prove("positive payment",small+[b>=0,B>=D(".997"),k>=D(".08"),2*v<=2-B-b-t,
          A*Abs(a)==B*b+p*q],A*Abs(a)/2-b*(v-k+t/2)>=p*q/2)
    # From V's failure, v+t/2 > .5-a(u-k)-q(h+H)-(q-t)/2.
    prove("lower wall",base+[Abs(a)<=D("2.6")*P*P,Abs(u-k)<=D(".42"),Abs(t-q)<=6*P**3,
          v+t/2>half-a*(u-k)-q*(h+H)-(q-t)/2],v+t/2>half-D("2.2")*P*P)
    prove("negative payment",small+[v+t/2>half-D("2.2")*P*P,k<=D(".081"),b<=0,
          inside(B,0,1),A>=0,A*Abs(a)+B*Abs(b)>=p*q],
          A*Abs(a)/2-b*(v-k+t/2)>=D(".412")*p*q)
    prove("path parameter",small+[inside(p,0,P),inside(q,0,P),h>=0,
          D(".997")*h+D(".412")*p*q<p*(D(".225")*(p+q)-D(".30")*P*P)],
          h<D(".226")*P*P)
    prove("ratio",small+[p>0,q>0,P==high(p,q),L>D(".412")*q,L+h>D(".412")*p,
          h<D(".226")*P*P,L<D(".225")*(p+q)-D(".30")*P*P],
          And(p>D(".82")*P,q>D(".82")*P))
    prove("joint payment",small+[inside(B,D(".997"),1),inside(k,D(".08"),D(".081")),
          v+t/2>half-D("2.2")*P*P,2*v<=2-B-Abs(b)-t],
          B*Abs(b)/2-b*(v-k+t/2)>=D(".912")*B*high(-b,0))
    prove("two payments",[A>=0,B>=0,A*a+B*b==-p*q,
          M>=D(".912")*A*high(-a,0),N>=D(".912")*B*high(-b,0)],M+N>=D(".912")*p*q)
    prove("sum strict losses",[h>=0,p>0,q>0,A>=q,M+N<(p+q)*L-(A-q)*h,
          L<D(".225")*(p+q)],M+N<D(".225")*(p+q)**2)
    prove("incompatible ratio",[P==high(p,q),p>D(".82")*P,q>D(".82")*P,P>0],
          D(".912")*p*q>D(".225")*(p+q)**2)


def cross():
    base = matrix+[p>0,inside(A,D(".70"),1),inside(B,D(".70"),1),
                   inside(H,-D(".803")*P,D(".803")*P)]
    prove("cross second side",base+[x>=D(".02")],-B*x+D(".54")*P*P+q*(half+H)-Abs(q)/2<0)
    prove("cross refinement",base+[D(".017")*Abs(b)<D("1.33")*P*p,
          A*A+b*b+p*p==1,A*r==C*p-b*t],And(Abs(b)<D(".198"),A>D(".978"),r>0))
    prove("cross centre",base+[Abs(b)<=D(".198"),inside(v,-D(".1"),half),
          A*u+b*(v-D(".02"))+p*(half+H)>half],u>D(".27"))
    point = base+[inside(u,D(".27"),half),inside(v,-D(".1"),half),Abs(b)<=D(".198"),
                  Abs(a)<=D(".71")]
    prove("cross extra point",point,And(
          Abs(A*(u-D(".505"))+b*(v-D(".02"))+p*(H-half))<=half,
          a*(u-D(".505"))+B*(v-D(".02"))+q*(H-half)>=-half))
    prove("cross lower face",point+[a<0],a*(u-D(".505"))-A*Abs(a)/2+Abs(a*r)/2<=0)
    prove("cross elimination",[p>0,C>0,C*b+p*t==-a,
          C*L<(u-D(".505"))*r+(v-D(".02"))*t,
          p*L>A*Abs(a)/2-b*(v-D(".02")+t/2)],
          0<p*(u-D(".505"))*r-p*t*t/2-C*A*Abs(a)/2-a*(v-D(".02")+t/2))
    prove("cross contradiction",point+[A>=D(".978"),r>=0,2*v<=2-B-Abs(b)-Abs(t),
          1-B<=D(".42")*Abs(b)+D("1.18")*P*P],
          p*(u-D(".505"))*r-p*t*t/2-C*A*Abs(a)/2-a*(v-D(".02")+t/2)<=0)


if __name__ == "__main__":
    sides()
    locate()
    motion()
    cross()
    print("PASS",rules.count)
