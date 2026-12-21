"""Exact real tests for the common signed-frame and projection calculations."""
from pathlib import Path
import sys

from z3 import Abs, And, Or, Q, Reals

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six-deletions"))
from rules import inside, prove, high, low

H = Q(1,2)


def frames():
    # Sign the columns in the distinguished row X. Put s²=X1²+X2².
    # Coordinates in the perpendicular plane use E=(s,-cU,-cV)
    # and F=(0,-V,U). This also works at s=0 with (U,V)=(1,0).
    c,s,u,v,x,y,z,a,b,d,e,t,r = Reals("c s u v x y z a b d e t r")
    unit = [c*c+s*s==1,u*u+v*v==1]
    prove("divide row",[s>0,x>=0,y>=0,x*x+y*y==s*s,u*s==x,v*s==y],
          And(u>=0,v>=0,u*u+v*v==1))
    prove("axis",[x*x+y*y==0],And(x==0,y==0))
    prove("basis",unit,And(s*s+c*c*(u*u+v*v)==1, c*s-s*c*(u*u+v*v)==0,
                            (-c*u)*(-v)+(-c*v)*u==0))
    # Reconstruction and the dot product after this orthogonal change.
    prove("row expansion",unit+[c*x+s*y==0,a==s*x-c*y],And(s*a==x,-c*a==y))
    prove("transverse expansion",[u*u+v*v==1,a==u*x+v*y,b==u*y-v*x],
          And(x==u*a-v*b,y==v*a+u*b))
    prove("dot product",[u*u+v*v==1], (u*x+v*y)*(u*z+v*t)+(u*y-v*x)*(u*t-v*z)==x*z+y*t)
    prove("perpendicular sign",[a*a+b*b==1,x*x+y*y==1,a*x+b*y==0,e==x*b-y*a],
          And(e*e==1,x==e*b,y==-e*a))
    prove("half angle",[c>=0,s>=0,c*c+s*s==1,t*(1+c)==s],
          And(inside(t,0,1),c*(1+t*t)==1-t*t,s*(1+t*t)==2*t))
    prove("half angle intervals",[inside(x,0,y),y<=1],
          And(x*(1+y*y)<=y*(1+x*x),(1-y*y)*(1+x*x)<=(1-x*x)*(1+y*y)))
    prove("sorted angles",unit+[c>=0,s>=0,u>=v,v>=0,c>=s*u,t*(1+c)==s,r*(1+u)==v],
          And(inside(t,0,Q(52,100)),inside(r,0,Q(415,1000))))
    prove("signs",[e*e==1],Or(e==1,e==-1))
    # Each matrix row is first signed and reordered, then the same
    # operation is applied to the marks and centre before shifting the wall.
    prove("wall coordinates",[e*e==1],
          e*x*((e*y-H)-(e*z-H))==x*(y-z))


def rotations():
    a,b,c,u,v,x,y,z,p,q,s,r,w,h,k = Reals("a b c u v x y z p q s r w h k")
    prove("violation",[],(Abs(x)>H)==Or(x>H,x< -H))
    prove("opposite violations",[b-x>H,b-y< -H],y-x>1)
    prove("Lagrange identity",[],(a*a+b*b+c*c)*(x*x+y*y+z*z) ==
          (a*x+b*y+c*z)**2+(a*y-b*x)**2+(a*z-c*x)**2+(b*z-c*y)**2)
    prove("close points",[r*r+x*x+y*y+z*z<=1],Abs(r)<=1)
    prove("midpoint",[x>H,y>H],(x+y)/2>H)
    prove("first face",[inside(c,0,1),s>=0,c*c+s*s==1,x<=1-(c+s*(u+v))/2,
          c*x+s*y>H],y>c*(u+v)/2)
    # When the two transverse projections fit, subtract the other
    # two columns. Only the normal displacement r remains.
    prove("Cramer", [a*q-b*p==w,w!=0,Abs(x*q-y*b)<=Abs(w)/2,Abs(a*y-p*x)<=Abs(w)/2],
          And(Abs((x*q-y*b)/w)<=H,Abs((a*y-p*x)/w)<=H,
              a*(x*q-y*b)+b*(a*y-p*x)==w*x,p*(x*q-y*b)+q*(a*y-p*x)==w*y))
    prove("near face",[c>0,a>=0,b>=0,x<=1-(a+b+c)/2,Abs(h)<=H,Abs(k)<=H,
          r==x-a*h-b*k],c*r<=H)
    prove("cyclic minor",[w*w==1,y==a*x+b*u+c*v,z==p*x+q*u+s*v,
          a*q-p*b==w*h,a*s-p*c==-w*k],a*z-p*y==w*(h*u-k*v))
    prove("division",[a!=0,x==a*u+b*v+c*w],u==(x-b*v-c*w)/a)
    prove("interval product",[inside(x,a,b),inside(y,c,s)],
          inside(x*y,low(low(a*c,a*s),low(b*c,b*s)),high(high(a*c,a*s),high(b*c,b*s))))
