"""Exact reductions for the tilted cases of Sixteen.PathChecks.

The interval traversals are motion/moving.cpp and sixteen/forced-points/cross196.cpp.
Use the same names for the two row coordinates and the projection variables.
"""
from pathlib import Path
import sys

from z3 import Abs, And, Or, Q, Reals, RealVal

sys.path.insert(0, str(Path(__file__).resolve().parent))
from frames import frames, rotations
import rules
from rules import inside, prove


def D(s):
    return RealVal(str(s))


H, E = Q(1,2), Q(1,10)
a,b,c,d,e,f,g,h,i,j,k,l,m,n,p,q,r,s,t,u,v,w,x,y,z = Reals(
    "a b c d e f g h i j k l m n p q r s t u v w x y z")


def support():
    # In each horizontal coordinate either the wall margin or the
    # rectangle bound of DiskBounds.lean suffices at centre height.
    prove("margin",[a>=0,b>=0,c>=0,a*a+b*b+c*c==1,d==1-(a+b+c)/2],
          inside(d,D(".13"),H))
    wall = [inside(d,D(".13"),H),inside(u,-E,d)]
    prove("upper offsets",wall+[inside(x,0,E)],Or(Abs(x-u)<=d,Abs(x-u)<=D(".3")))
    prove("bottom offsets",wall+[p>=0,inside(l,0,D(".02")),l<=p,Abs(x-p)<=l,
          Or(And(u<=0,p<=D(".17")),And(u>=0,p<=D(".275")),
             And(u>=Q(1,4),p<=D(".524")))],Or(Abs(x-u)<=d,Abs(x-u)<=D(".3")))
    prove("two small offsets",[Abs(x)<=D(".3"),Abs(y)<=D(".3")],x*x+y*y<=H*H)
    prove("extension probes",[inside(t,0,D(".15"))],
          And(inside(t,0,D(".275")),D(".524")-D(".95")*D(".02")==D(".505"),
              inside(D(".524")-D(".93")*t,D(".02"),D(".524"))))
    prove("upper sign",[Abs(a)<=H,z>=0,f>=0,Abs(a+z*f)>H],And(a+z*f>H,f>0))
    prove("motion slope",[h<=E,a+h*(x+y/5)>H,a+E*(x+y/5)<=H],x+y/5<0)
    prove("cross slope",[a+y/50>H,a+E*(x+y)<=H],x+4*y/5<0)
    # Choose the bottom square corner in the direction opposite (Xj,Yj).
    prove("lower slack",[l>=0,a-l*Abs(x)-l*Abs(y)>=-H,a<=H,
          inside(z,0,1),j>=0,Abs(a-z*j)>H],And(a-z*j< -H,j>l*(Abs(x)+Abs(y))))
    bottom = [x*x+y*y+j*j==1,j>l*(Abs(x)+Abs(y))]
    prove("moving bottom",bottom+[l==D(".02")],j>D(".019"))
    prove("cross bottom",bottom+[inside(l,0,D(".019"))],j>l/2)


def determinants():
    # Cofactors of two different columns in the signed parametrization.
    unit = [c*c+s*s==1,u*u+v*v==1,a*a+b*b==1,e*e==1]
    X = [s*a,-c*a*u-e*b*v,-c*a*v+e*b*u]
    Y = [s*b,-c*b*u+e*a*v,-c*b*v-e*a*u]
    Z = [c,s*u,s*v]
    for i in range(3):
        nj,nk = (i+1)%3,(i+2)%3
        prove(f"minor {i}",unit,And(Z[i]*X[nj]-Z[nj]*X[i]==e*Y[nk],
                                      Z[i]*Y[nj]-Z[nj]*Y[i]==-e*X[nk]))
    # Height elimination. a and b are the full horizontal projections.
    prove("common",[f>0,j>0,a+f*(H+d-z)>H,b+j*(-H-z)<-H],
          (j-H)*f-H*j+j*(a+f*d)-f*b>0)
    prove("common expansion",[a==x*(s-u)+y*(t-v),b==g-p*u-q*v],
          j*(a+f*d)-f*b==(f*p-j*x)*u+(f*q-j*y)*v+j*(x*s+y*t+f*d)-f*g)
    prove("same",[a+f*(H+d-z)>H,b+f*(-H-z)<-H],f-1+a+f*d-b>0)
    prove("same expansion",[a==x*(s-u)+y*(t-v),b==g-x*u-y*v],a-b==x*s+y*t-g)
    prove("h cut",[h>=0,a<=x,b<=y,a+b*h>0],x+y*h>=0)


def projected():
    # Cramer in frames.rotations recovers the other two coefficients.
    # Orthogonality then bounds the offending projection.
    prove("normal residual",[a>=0,b>=0,Abs(h)<=H,Abs(k)<=H,l>=0,
          c>0,u<=1-(a+b+c)/2],c*(u-l+a*h+b*k)<=H)
    prove("subtract columns",[x==a*h+b*k,y==m*h+n*k,w*a+v*m==c*r,w*b+v*n==c*s],
          w*x+v*y==c*(r*h+s*k))
    prove("motion positive Q",[c>D(".94"),Abs(p)<=1,inside(u,-E,H),
          inside(k,D(".08"),E),v>=0,p*(k-u)+q*v>c/2],q>0)
    # For the cross test, d is |H_f|, c is -L_f, and p = +/- Z_m.
    prove("small transverse",[c>D(".94"),c*c+d*d<=1,d>=0],d<=D(".35"))
    prove("other entries",[inside(d,0,D(".35")),x*x+y*y+d*d==1],
          Abs(x)+Abs(y)>=1-d*d)
    prove("offset",[inside(u,-E,H),u<=1-(d+1-d*d)/2,inside(k,0,D(".02"))],
          2*Abs(k-u)<=1-d+d*d)
    prove("projected normal",[c>D(".94"),inside(d,0,D(".35")),p*p<=c*c+d*d],
          Abs(p)*(1-d+d*d)<=c)
    prove("cross positive Q",[Abs(p)*(1-d+d*d)<=c,2*Abs(k-u)<=1-d+d*d,v>=0,
          p*(k-u)+q*v>c/2],q>0)
    prove("projected cut",[j>0,q>0,p*(k-u)+q*(H+d-z)>c/2,b+j*(-H-z)<-H],
          j*(-c/2+q/2+p*k+q*d)+q*(j/2-H-b)-j*p*u>0)


if __name__ == "__main__":
    frames()
    rotations()
    support()
    determinants()
    projected()
    print(f"PASS {rules.count} tilted-frame and projection checks")
