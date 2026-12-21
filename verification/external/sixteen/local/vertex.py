"""Reductions to the grouped-corner interval test and the rotation charts."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / 'six-deletions'))
from z3 import Abs, And, If, Or, Q, Reals, RealVal
import rules
from rules import H, high, inside, low, prove

D = RealVal


def rotation():
    a,b,c,r,v,w,x,y,z = Reals("a b c r v w x y z")
    # Among the 24 rotations of a cube, maximize the absolute scalar
    # part. Compare with both quarter turns and all signed third turns.
    prove("quarter",[(1+Abs(a))**2<=2],Abs(a)<Q(27200,65536))
    prove("third",[(1+Abs(a)+Abs(b)+Abs(c))**2<=4],Abs(a)+Abs(b)+Abs(c)<=1)
    prove("radial chart",[r>0,Abs(a)<=r,Abs(b)<=r,Abs(c)==r],
          And(Abs(a/r)<=1,Abs(b/r)<=1,Abs(c/r)==1))
    prove("strict radial sign",[r>0,r*(v+r*w)>0,v<=0],w>0)
    prove("half angle",[x>=0,y>=0,x*x+y*y==1,z==y/(1+x)],
          And(inside(z,0,1),2*z==y*(1+z*z),1-z*z==x*(1+z*z)))
    prove("violations",[x>H,y< -H,Abs(z)<=H],And(x>z,z>y,x-y>1))
    prove("midpoint",[x>H,y>H],(x+y)/2>H)


def projection():
    p,s,A,B,U,V,u,v,w,k,h,J = Reals("p s A B U V u v w k h J")
    n = (-p,-s*A,s*B)
    m = (s*U,-p*A*U+B*V,p*B*U+A*V)
    l = (s*V,-p*A*V-B*U,p*B*V-A*U)
    delta = D('.1')
    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))
    # The first coordinates in the orthogonal complement are sU,sV.
    t = A*v+B*w
    r = (-u,-v,w)
    prove("projections",[k==-s*u+p*t,h==-B*v+A*w],
          And(dot(n,r)==p*u+s*t,dot(m,r)==U*k+V*h,dot(l,r)==V*k-U*h))
    uv = [U>=0,V>=0,U*U+V*V==1,J==(U+V)/2]
    for i in range(3):
        prove("basis",uv,And(U*m[i]+V*l[i]==(s,-p*A,p*B)[i],
                              V*m[i]-U*l[i]==(0,B,A)[i]))
    prove("mixed bounds",uv+[U*k+V*h<=H,V*k-U*h<=H,V*k-U*h>=-H],And(k<=J,h<=J))
    # A violated constraint at C or at C-.3 e_z forces the ordering.
    for gap in (D(0),D('.3')):
        x,y,z = Reals("x y z")
        prove("order",[z*(H-gap)>0,-delta*x>(delta+gap)*z,-delta*y>(delta+gap)*z],
              And(z>0,-x>(1+10*gap)*z,-y>(1+10*gap)*z))
    d,t,L,K = Reals("d t L K")
    box = [p>0,s>0,p*p+s*s==1,u<=1-p/2-s*J]
    prove("k lower",box+[p*u+s*t>H],-s*u+p*t>J-s/(1+p))
    prove("t lower",box+[p*u+s*t>H+s*d],t>p*J+s**3/(2*(1+p)**2)+d)
    prove("h lower",[A>0,B>0,A*A+B*B==1,v<=d,A*v+B*w>L],
          B*(-B*v+A*w)>A*L-d)
    prove("m upper",[p>=0,A>=B,B>=0,U>=0,V>=0],m[1]<=m[2])
    prove("l positive",[p>0,A>0,B>0,l[2]>=0,*uv],And(V>0,l[1]<=0))
    x,y,z = Reals("x y z")
    prove("n lower",[x>=z,y>=z,z>=0,x*x+y*y+z*z==1],(x+y)/10+z<1)
    # Retain the signed inequalities of vertex.cpp after undoing
    # the positive factors B(1+p)^2 and 1+p.
    t,M,N,G = Reals("t M N G")
    prove("m lower",[k>K,h>G,U>=0,V>=0,U*K+V*G+t>=-H],U*k+V*h+t>=-H)
    prove("l lower",[k>K,U>=0,V>0,k==U*M+V*N,M<=x,K-U*x+V*(H+t)>=0],N+t>=-H)
    prove("l upper",[k<=x,h>G,U>=0,V>=0,V*x-U*G+t<=H],V*k-U*h+t<=H)
    # Compare D with Q for the two upper tests, with P for the lower.
    prove("upper Q",[y<=z,z>=0],y/10-z*D('1.1')<=0)
    prove("lower P",[x>=0,z<=0],x/10-z*D('1.1')>=0)


def small():
    p,s,A,B,U,V,a = Reals("p s A B U V a")
    basis = [U>=0,V>=0,U*U+V*V==1,a>=D('.66'),inside(B,0,D('.243'))]
    first = a*U+(2*a-B)*V+Abs(a*U-B*V)
    prove("two arcs",basis,first>=2*a-B*B/a)
    prove("norm",[p>=0,inside(s,0,D('.8')),p*p+s*s==1],2*p+s>=2)
    for upper,amin,ap,linear,error,gap in (
        ('.05','.998','.69','.2','2.5','0'),('.243','.97','.66','.78','2.56','.3')):
        box = [p>=s*A,s>0,A>0,p*p+s*s==1,A*A+B*B==1,B>0]
        if gap!='0':
            prove("cutoff",box+[A>4*B],B<D(upper))
        prove("small bounds",box+[B<=D(upper)],
              And(A>D(amin),s<D('.72'),p*A>D(ap),A+B>=1))
        prove("positive remainder",[A>D(amin),A*A+B*B==1,A+B>=1,
              a>D(ap),B>0,B<=D(upper)],
              And(2*A-2-B*B/a+D('.2')*B*(A+B)+2*A*D(gap)*B>=
                  D(linear)*B-D(error)*B*B,D(linear)*B>D(error)*B*B))
    # Substitute the wall bound for d in the strict h comparison.
    d,L,J = Reals("d L J")
    prove("wall sum",basis+[A>0,a==A*p,J==(U+V)/2,L>=p*J,
          d==1-(s*A+Abs(B*V-a*U)+a*V+B*U)/2],
          2*A*L-2*d-2*B*J>=first+A*s-2)


def main():
    n = rules.count
    rotation()
    projection()
    small()
    print("PASS",rules.count-n,"rotation and grouped-vertex implications")


if __name__=='__main__':
    main()
