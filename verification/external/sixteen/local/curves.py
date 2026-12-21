"""From the three assigned violated faces to the hypotheses of arc16.cpp."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / 'six-deletions'))
from z3 import Abs, And, If, Or, Q, Reals, RealVal
import rules
from rules import H, high, inside, low, prove

D = RealVal

def normals():
    # Columns (-p,q,s), (-r,h,-c), (k,-B,g), in the chart based at F.
    p,q,s,r,h,c,k,B,g,u,v,x,y,z = Reals("p q s r h c k B g u v x y z")
    a = Abs(k)
    F = 1-k*k
    wall = [a<D('.2'),Abs(g)<D('.4'),B>D('.85'),B<=1]
    plane = [p*p+r*r==F, B*B+g*g==F]
    shape = [inside(x,0,1), inside(y,0,1), inside(z,0,1),
             x<s/2,y<c/2,z<B/2,1-z<D('.6')*B,s/2-p/10<=x]
    prove("signs",wall+shape,And(s>0,c>0,p>0,z>D('.4'),z<=D('.5')))
    prove("minor sign",wall+[s>0,s<=1,c>0,p>0,r>-D('.05'),Abs(p*c+r*s)==B],
          p*c+r*s==B)
    # Cross product fixes the remaining signs. Solve for s and c by
    # the orthogonality of rows one and three and the signed minor.
    prove("solve", [p*c+r*s==B,p*s-r*c==k*g],
          And((p*p+r*r)*s==r*B+p*k*g,(p*p+r*r)*c==p*B-r*k*g))
    prove("transverse", [B*q==s*g-p*k,B*h==-c*g-r*k,B>0],
          And(q==(s*g-p*k)/B,h==-(c*g+r*k)/B))
    bad = wall+[r<=0,p>0,p<=1,s>0,F*s==r*B+p*k*g]
    prove("r nonpositive",bad,And(a>0,-r<=D('.471')*a,s<=D('.417')*a))
    prove("lower p",[a<D('.2'),Abs(r)<=D('.471')*a,p>0,p*p+r*r==F],
          And(p>D('.97'),1-p<=D('.621')*k*k))
    prove("first wall",[0<a,a<D('.2'),1-p<=D('.621')*k*k,0<=x,x<D('.417')*a/2],
          p*(1-x)+D('.4')*a>1)
    prove("cost of k", [inside(z,D('.4'),H)],If(k>=0,k*z,k*(z-1))>=D('.4')*a)
    # At the limiting offset too, the second positive violation is
    # the only possibility. Strictness is provided by the other owner.
    for d in (D('.16'),D('.18')):
        J = low(d,p/2)
        prove("far segment",wall+shape+[r>0,r<=1,p>0,p*p+s*s<=1,inside(u,0,J)],
              And(inside(-s/2-p*u,x-1,x),c/2-r*u>=y-1,inside(k*u-g/2,z-1,z)))
        bound = 1-p-r+(p*s+r*c)/2-J*r*r-D('.4')*a
        prove("slack", [p>0,r>0,x<s/2,y<=c/2-r*J,p*(1-x)+r*(1-y)+D('.4')*a<=1],
              And(bound>0,p*(s/2-x)+r*(c/2-J*r-y)<=bound))
        prove("small p", [inside(p,0,D('.36')),r>0,p*p+r*r==F,a<=D('.2')],
              And(r>D('.91'),1-r<=D('.189')*p+D('.105')*a))
        prove("small p majorant",wall+[p>0,inside(r,0,1),c*F==p*B-r*k*g],
              c<=D('1.042')*p+D('.417')*a)
        prove("cutoff", [inside(p,0,D('.36')),inside(r,D('.91'),1),
              1-r<=D('.189')*p+D('.105')*a,s<=1,c<=D('1.042')*p+D('.417')*a],bound<=0)


def scale():
    p,s,q,r,c,h,B,g,k,u,R,H0,S,Q0,j = Reals("p s q r c h B g k u R H0 S Q0 j")
    F = 1-k*k
    prove("normalization",[r>0,r<=1,Abs(k)<=1,j>0,Or(j==r,j*j==Abs(k)),j>=r,
          j*j>=Abs(k),r==j*R,k==j*j*H0],
          And(j<=1,inside(R,0,1),Abs(H0)<=1,Or(R==1,Abs(H0)==1)))
    prove("scaled components",[s==j*S,q==j*Q0,r==j*R,k==j*j*H0,j>0,
          F*s==r*B+p*k*g,B*q==s*g-p*k],And(F*S==R*B+p*j*H0*g,B*Q0==S*g-p*j*H0))
    prove("rationalize",[p*p+r*r==F,B*B+g*g==F],
          And((1-p)*(1+p)==r*r+k*k,(B-F)*(1+B)==B*k*k-g*g))
    prove("mixed terms", [F*s==r*B+p*k*g,F*c==p*B-r*k*g],
          F*((p*s+r*c)/2-p*r)==p*r*(B-F)+(p*p-r*r)*k*g/2)
    prove("separate",[],1-p-r+(p*s+r*c)/2==(1-p)*(1-r)+(p*s+r*c)/2-p*r)
    prove("scale first", [j>0,r==j*R,k==j*j*H0],
          And(r*r+k*k==j*j*(R*R+j*j*H0*H0),
              r*(B*k*k-g*g)==j*j*(r*B*j*j*H0*H0-R*g*g/j)))
    # The positive term uses H² instead of j²H². This is an upper
    # bound. In the negative term use the upper endpoint u of the box.
    prove("upward enclosure", [p>0,B>0,r>0,R>0,j>0,j<=1,u>=j],
          p*r*B*j*j*H0*H0-p*R*g*g/j <= p*r*B*H0*H0-p*R*g*g/u)
    a,b,d,t,w = Reals("a b d t w")
    scaled = [j>0,t==j*a,b==D('.51')*a*a,r==j*R,k==j*j*H0,s==j*S,q==j*Q0]
    prove("undo scaling",scaled,
          And(p*(s*t-p*D('.51')*t*t)==j*j*p*(S*a-p*b),
              p*(s/2-p*t-q*(H-w))==j*p*(S/2-p*a-Q0*(H-w)),
              r*(c/2-d*r-r*t-h*(H-w))==j*R*(c/2-d*r-r*j*a-h*(H-w))))


def inclusion():
    p,q,s,r,h,c,k,B,g,t,v,u,x,y,z,D0 = Reals("p q s r h c k B g t v u x y z D0")
    b = D('.51')
    T,V = b*t*t,b*v*v
    box = [inside(t,0,D('.26')),inside(v,0,t)]
    # Avoid the three negative violations by distances to A, B0, C0.
    for X,Y,Z in ((-T,0,H-t),(-v,H-V,0)):
        for l,m in ((0,H),(0,-H),(-H,0)):
            prove("distance",box,X*X+(Y-l)**2+(Z-m)**2<=1)
        prove("third",box+[Abs(k)<D('.2'),Abs(g)<D('.4'),B>D('.85'),z>D('.4')],
              X*k-Y*B+Z*g<=z)
    prove("second",box+[inside(r,0,D('.75')),c>=H],r*T-c*(H-t)<=0)
    prove("monotone",box,inside(V,0,T))
    prove("P first", [p>0,p*(s/2-x)<=D0,p*(s*t-p*T)>=D0], p*T+s*(H-t)<=x)
    for a,b1,l,o,U in ((p,q,s,x,0),(r,h,c,y,D('.16')*r)):
        prove("Q upper", box+[a>0,a*(l/2-U-o)<=D0,a*(l/2-U-a*t-b1*(H-V))>=D0],
              a*v+b1*(H-V)<=o)


if __name__ == '__main__':
    normals()
    scale()
    inclusion()
    print("PASS",rules.count,"wall, scaling and curve implications")
