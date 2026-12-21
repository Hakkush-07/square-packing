"""Analytic branches omitted by transverse.cpp, shield.cpp and junction.cpp."""
from pathlib import Path
import sys

from z3 import Abs, And, Or, Q, Reals, RealVal

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"six-deletions"))
import rules
from rules import prove, inside, low


def D(s):
    return RealVal(str(s))


a,b,c,d,e,h,k,l,m,n,p,q,r,s,t,u,v,w,x,y,z = Reals("a b c d e h k l m n p q r s t u v w x y z")


def unit(x,y):
    return [x>=0,y>=0,x*x+y*y==1]


def transverse():
    # s and c are the complementary and vertical parts of the unused
    # column. A,B describe its horizontal direction, X,Y the other Z's.
    prove("short chord",[inside(x,0,D(".4")),inside(y,0,D(".2"))],
          4*(x*x+y*y)<D(".914")**2)
    prove("half chord floor",unit(x,y)+unit(c,s),x+y-s*x*y>=D(".914"))
    prove("equal signs",[inside(x,0,D(".4")),inside(y,0,d/2),a>=0,b>=0,
          w>=D(".8")*b,w>=a*d],2*Abs(b*x-a*y)<=w)
    prove("disk cut",[inside(x,0,D(".37"))],x*x<=D(".393")**2)
    prove("near vertical",unit(s,c)+[s<=D(".4"),inside(x,0,D(".23")),
          inside(y,0,D(".44"))],4*(x*x+y*y)<=1)
    prove("fallback same",unit(x,y),D(".6")*x+D(".5")*y<=1)
    prove("opposing chords",[u>=0,l<=0,v>=0,w<=0, u-w>=Q(1,2),v-l>=Q(1,2),
          Or(z+w>0,z+v<0),Abs(z)<=Q(1,2)],Or(z+u>=Q(1,2),z+l<=-Q(1,2)))
    prove("shield", [inside(x,D(".37"),1),inside(d,D(".13"),Q(1,2)),x<=Q(1,2)+d],
          Or(Abs(x-D(".6"))<=d,And(d<D(".23"),Abs(x-D(".6"))<=D(".23"),
             Or(x<D(".4"),d<D(".2")))))
    # The upper bound of .001 skipped in mode zero.
    small = unit(a,b)+unit(c,s)+unit(x,y)+[b<=D(".001")]
    d2 = 2-s*b-Abs(a*y-b*c*x)-a*x-b*c*y
    G = x+y-s*x*y-a*d2
    alt = (1-a)**2+(1-s*x)*y+a*s*b+a*b*c*y+a*Abs(b*c*x-a*y)-2*y*y
    prove("stable expansion",unit(a,b)+unit(x,y)+[s>=0,c>=0],G>=alt)
    prove("absolute value", [inside(s,0,1)],Abs(z)>=(1-s)*z)
    prove("small Y",small+[y<=4*b],And(a>=D(".999"),x>=D(".999")))
    prove("small Y remainder",[inside(a,0,1),inside(x,0,1),inside(s,0,1),y>=0],
          (1-s*x)*y>=(1-s)*a*a*y)
    prove("angle minimum",unit(c,s),s+(1-s)*c>=Q(23,27))
    prove("small Y payment",[inside(y,0,4*b),b<=D(".001"),a>=D(".999"),
          x>=D(".999"),s>=0,c>=0,s<=1,s+(1-s)*c>=Q(23,27)],
          -2*y*y+a*b*(s+(1-s)*c*x)>=D(".8")*b)
    prove("large Y lower",unit(a,b)+[a>=D(".999"),x>=0,y>=0,s<=1,c>=0,
          x+y>=1+D(".828")*x*y],G>=D(".65")*x*y+a*b*(s+c*(y-x)))
    prove("sum gap",unit(x,y),x+y>=1+D(".828")*x*y)
    prove("small X",small+[x<=4*b],And(a>=D(".999"),y-x>=D(".99")))
    prove("small X payment",[a>=D(".999"),y-x>=D(".99"),s>=0,c>=0,s+c>=1],
          a*(s+c*(y-x))>=D(".8"))
    prove("large X",unit(x,y)+[x>=4*b,y>=4*b,b>=0],D(".65")*x*y>=D("1.8")*b)
    prove("large X loss",[inside(x,0,1),y>=0,a>=0,a<=1,b>=0,c>=0,c<=1,s>=0],
          a*b*(s+c*(y-x))>=-b)


def junction():
    # Write p,q for the two relevant minors divided by s. The columns
    # with positive vertical components su,sv supply the two violations.
    prove("different axes",[],D(".8")**2+2*D(".1")**2<1)
    xu,yu = e*c*q*u-p*v,-e*c*p*u-q*v
    xv,yv = e*c*q*v+p*u,-e*c*p*v+q*u
    correction = e*(p+q)*c*u*v-p*v*v-q*u*u
    prove("elimination",unit(u,v),
          u*(xv*x+yv*(y-D(".1")))-v*(xu*(x-D(".1"))+yu*y)
          ==p*x+q*y+D(".1")*correction)
    # p,q<=0. Take a Euclidean norm before separating c and s.
    prove("negative coefficients",unit(u,v),
          (D(".13")+D(".1")*v*v)**2+(D(".13")+D(".1")*u*u)**2<=D(".0698"))
    prove("negative payment",unit(p,q)+[x*x+y*y<=D(".0698")],
          And(p*x+q*y<=D(".26421"),p+q<=D("1.41422")))
    prove("negative slack",unit(c,s)+[inside(t,0,Q(1,2))],
          Q(1,2)+(D(".414")-D(".8")*s)*t>=D(".26421")+D(".070711")*c)
    # p,q>=0. If C<=0 use sharp_chord_bound. Otherwise compare the
    # weighted row norms at the two columns separately.
    prove("weighted",unit(p,q),And(p*xu+q*yu==-v,p*xv+q*yv==u))
    prove("positive correction",unit(p,q)+unit(u,v)+[u>=v,p*v>=q*u],
          (u-v)*(p*v-q*u)<=D("1.415")*(u+v-p-q))
    prove("pair sum",unit(p,q),p+q<=1+p*q)
    prove("large product",[s>=0,c<=1,c>=0,x>=0,y>=D(".8")*x,t>=0],
          t+s*(y-D(".8")*x)>=D(".142")*c*t)
    prove("small product",unit(c,s)+[x>=0,inside(y,0,D(".8")*x),t>=D(".828")*x-y],
          t+s*(y-D(".8")*x)>=D(".142")*c*t)
    opposite()


def opposite():
    # p is now the magnitude of the negative coefficient. h=min(u,v).
    dom = unit(p,q)+unit(r,h)+[r>=h]+unit(c,s)
    f = c*p*h+Abs(c*p*r-q*h)
    j = c*p*(r-h)+q*h
    for sign in (-1,1):
        prove("row norm "+str(sign),[a>=0,b>=0,r>=h,h>=0],
              Abs(a*r+sign*b*h)+Abs(a*h-sign*b*r)>=
              b*r+low(a*h+Abs(a*r-b*h),a*(r-h)+b*h))
    prove("upper correction",dom+[e*e==1],And(
          e*(q-p)*c*r*h+p*h*h-q*r*r<=p*r*r-q*h*h+c*Abs(p-q)*r*h,
          e*(q-p)*c*r*h+p*r*r-q*h*h<=p*r*r-q*h*h+c*Abs(p-q)*r*h))
    prove("stable difference",unit(p,q)+unit(r,h),
          r+q*q*r-2*q==-(1+q*q)*h*h/(1+r)+(p*p/(1+q))**2)
    tiny = dom+[p<=D(".004"),h<=D(".004")]
    prove("tiny range",tiny,And(1-p*p<=q,1-h*h<=r,inside(c*p,0,p)))
    local = [inside(p,0,D(".004")),inside(h,0,D(".004")),inside(t,0,p),
             inside(q,1-p*p,1),inside(r,1-h*h,1)]
    prove("tiny first",local,q*Abs(t*r-q*h)>=Abs(h-t)-2*(h*h+p*p))
    prove("tiny second",local,q*(t*(r-h)+q*h)>=Abs(h-t)-2*(h*h+p*p))
    prove("tiny remainder",local+[inside(s,0,1)],q*s*p-2*h*h/(1+r)>=s*p-2*(h*h+p*p))
    prove("piecewise linear",[p>=0,h>=0,c>=0,s>=0,s<=1,c<=1,
          s-D(".48")+c*(D(".98")-D("1.6")*s-D(".2")*c)>=0,
          s+c>=1,D("1.6")*s+D(".2")*c<=D("1.8")],
          (1-D("1.6")*s-D(".2")*c)*h+(s-D(".46"))*p+Abs(h-c*p)>=D(".02")*(h+p))
    prove("quadratic remainder",tiny,D(".02")*(h+p)>=4*(h*h+p*p))


if __name__ == "__main__":
    transverse()
    junction()
    print(f"PASS {rules.count} transverse and junction estimates")
