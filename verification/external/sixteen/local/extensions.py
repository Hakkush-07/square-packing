"""Boundary cases of the grouped-arrow, oblique chord and side checks."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / 'six-deletions'))
from z3 import Abs, And, If, Or, Q, Reals, RealVal
import rules
from rules import H, high, inside, low, prove

D = RealVal


def in_group(x,y):
    # Upper left segment through (0,.12),(.1,.14), then the
    # descending segment ending at (.505,.02).
    return And(inside(x,0,D('.505')),y>=0,y<=D('.12')+x/5,
               D('.12')*(x-D('.1'))+D('.405')*(y-D('.14'))<=0)


def in_patch(x,y):
    return And(inside(y,0,D('.275')),0<=x,D('.275')*x+D('.249')*y<=D('.275')*D('.524'))


def patches():
    x,y,t,u,v,r,w,a,b = Reals('x y t u v r w a b')
    prove("small bottom", [inside(x,0,D('.1')),inside(y,0,D('.1'))],in_group(x,y))
    for x0,y0 in (('.02','.124'),('.1','.14'),('.17','.02'),('.275','.02'),
                  ('.505','.02'),('0','.12'),('0','.02')):
        prove("group vertices",[],in_group(D(x0),D(y0)))
    for d in (1,2,5,10,20,50,100,120,140):
        # Integer quotient in pairgroup.cpp is exact on its grid.
        assert (405*100000*max(0,d-20))%120==0
        prove("asymmetric samples",[],in_group(D('.505')-Q(405*max(0,d-20),120000),Q(d,1000)))
    prove("ordinary sample",[inside(t,0,D('.15')),inside(u,D('.25'),H)],
          in_patch(low(D('.524')-D('.93')*t,u+D('.275')),t))
    prove("ordinary tip",[inside(u,0,H)],in_patch(low(D('.505'),u+D('.275')),D('.02')))
    prove("cut height",[inside(t,H,D('.505')),inside(w,-H,H)],
          And(inside((t-w)/(D('.505')-w),0,1),
              (1-(t-w)/(D('.505')-w))*w+(t-w)/(D('.505')-w)*D('.505')==t))
    # Both arrows meet at (.5,-.5,.52), or on the segment at
    # height .57 determined by the second ordinary test.
    for h in (D('.02'),D('.07')):
        # The two systems are (x-.5,z-.5,-y) and (-y-.5,z-.5,x).
        prove("join axes", [inside(t,0,D('.005')),x==H,-y-H==t,w-H==h],
              And(x-H==0,inside(-y,H,D('.505')),-y==H+t))
    prove("ordinary near lower", [inside(r,0,D('.05'))],
          -D('.70')*D('.005')+D('1.343')*r*r<0)
    prove("ordinary near upper", [inside(r,0,D('.05')),a>=1-D('1.002')*r*r,w>D('1.01')*r],
          w*a>r)
    prove("asymmetric top", [r>0],D('.2')*r*r+D('.1')*(high(a,0)+high(b,0))>
          D('.02')*b)
    prove("upper violation",[a*x+b*(y-t)-r*v<0,x==D('.1'),y==D('.1')],
          D('.1')*a+(D('.1')-t)*b<v*r)
    prove("extra lower", [inside(r,0,1),inside(t,0,D('.019')),r*r>t*t*(1-r*r)],r>t/2)
    prove("sloped lower", [inside(u,D('.25'),H),inside(x,D('.1'),D('.505')),
          inside(t,0,D('.019'))],x+t-u<D('.3'))


def oblique():
    a,b,x,y,u,v,h,l,r,T,p,q = Reals('a b x y u v h l r T p q')
    # When both extrapolated missed points violate distinct faces
    # and the second y-component is positive, move the centre onto
    # the horizontal line. The closed inequalities persist.
    common = [a>0,b>0,h>=0,inside(l,D('.3'),D('.52')),y>0,a*y>=b*x,
              a*l+x*h+u>H,b*(T-l)+y*(r-h)-v>H]
    m = l+h*high(x,0)/a
    prove("oblique move",common,And(a*m+u>H,b*(T-m)+y*r-v>H,m>=l))
    prove("upper cutoff",[b>0,b*(T-D('.52'))+y*r-v<=H,b*(T-p)+y*r-v>H],p<D('.52'))
    prove("weighted sum",[a>0,b>0,h>0,y<=0,r>=0,a*l+x*h+u>H,b*(T-l)+y*(r-h)-v>H],
          a*b*T+(b*x-a*y)*h+b*u-a*v>(a+b)/2)
    prove("longitudinal", [p<=0,q>=0,q-p>=D('.828')],
          And(Or(p<=-D('.2'),q>=D('.62')),Or(p<=-D('.1'),q>=D('.7'))))
    prove("distances", [inside(x,0,D('.3')),inside(y,0,D('.18'))],x*x+y*y<D('.393')**2)


def side():
    x,y,z,d,e,u,v,r = Reals('x y z d e u v r')
    # Derive the centre ranges in the paired-mark branch of standard_pair.cpp.
    small = [inside(y,D('.277'),D('.35')),inside(z,y,H)]
    prove("standard order",small,y*y+(H-z)**2<D('.393')**2)
    prove("standard large",[inside(y,D('.35'),D('.4')),inside(z,y,H)],
          (y-D('.6'))**2+(z-D('.6'))**2<D('.393')**2)
    prove("standard x", [inside(x,D('.4'),H),inside(y,D('.35'),D('.4')),inside(z,y,H)],
          (H-x)**2+(y-D('.6'))**2+(z-D('.6'))**2<H*H)
    prove("wrong sign", [y<=-D('.3'),Abs(z)>=H],(y-H)**2+z*z>Q(3,4))
    # Width and wall refinements, with a row normalized by its
    # largest entry. Use an axial and a tilted violation separately.
    prove("upper tilt", [inside(x,0,1),v>=0,u<=v,x*u+y>v], y>0)
    prove("normalized columns",[x*x+y*y+z*z==1,x>=0],(1-x)*(1+x)==y*y+z*z)
    # Axial interval endpoints can be chosen independently from
    # the three prescribed points on the coordinate axes.
    for z0 in (D(0),-H):
        prove("central axial", [inside(x,-H,H),inside(y,-H,H),inside(z,-H,H),
              inside(-H-x,-H,H),inside(H-y,-H,H),inside(z0-z,-H,H)],
              And(inside(x,-H,0),inside(y,0,H),(-H-x)**2<=H*H,(H-y)**2<=H*H,z*z<=H*H))
    # In case 19 the lifted numerator is the same polynomial after
    # dividing by r. The denominator remains positive on r=0.
    prove("quaternion scale",[r>0],
          And(1+(r*x)**2+(r*y)**2+(r*z)**2>0,
              2*r*z+2*(r*x)*(r*y)==r*(2*z+2*r*x*y),
              1+(r*x)**2-(r*y)**2-(r*z)**2==1+r*r*(x*x-y*y-z*z)))


if __name__=='__main__':
    patches()
    oblique()
    side()
    print("PASS",rules.count,"grouped-arrow, chord and side implications")
