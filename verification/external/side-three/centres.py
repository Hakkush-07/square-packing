"""Centre estimates for the single-edge assignment and relay tests.

Work in the centred container, with exact rational constants. The inputs
for each implication are walls, the preceding bounds, or consequences of
the ball, box, disk, chord and incidence lemmas named in the proof guides.
"""
from pathlib import Path
import sys
from z3 import Abs, And, Bools, Implies, Not, Or, Q, Reals, RealVal

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"six-deletions"))
import rules
from rules import high, inside, prove


def D(s):
    return RealVal(str(s))


H, T, L = Q(1,2), Q(1,10), Q(3,5)
disk, shifted, chord = D(".393"), D(".437"), D(".207")
x,y,z,u,v,w,a,b,c,d,p,q,r,s,t = Reals("x y z u v w a b c d p q r s t")
ordered = [0<=z,z<=y,y<=x,x<=1]
wall = [inside(d,D(".13"),H),x<=H+d]
norm = x*x+y*y+z*z
joins = (x-H/2)**2+(y+H/2)**2+(z+H/2)**2


def order():
    # Missing the leading face, followed by missing the leading edge.
    prove("small face",ordered+[x<=H,norm>x],
          And(z*z>y-2*y*y,y>Q(1,3)))
    prove("low centre",ordered+[x<=D(".4"),norm>x],And(z*z>D(".08"),
          (x-H)**2+(y-H)**2+z*z<=H*H,
          (x-L)**2+(y-L)**2+(z-H)**2<=H*H))
    for a,b,c in ((H,L,L),(L,H,L)):
        prove("low triple",ordered+[x<=D(".4"),norm>x],
              (x-a)**2+(y-b)**2+(z-c)**2<=H*H)
    prove("small transverse disk",ordered+[y<=D(".277")],y*y+z*z<=disk*disk)
    prove("edge disk",ordered+[y<=D(".277"),y+z>H],(H-y)**2+z*z<=disk*disk)
    prove("central edge",ordered+[x>D(".4"),y>D(".277"),x<=H],
          (x-H)**2+(y-H)**2+z*z<=H*H)
    middle = ordered+[x>=H,y>D(".277"),y<=H,(H-y)**2+z*z>disk*disk]
    prove("missed edge",middle,And(y>D(".37"),z>D(".3")))
    for b,c in ((L,L),(H,L),(L,H)):
        prove("middle triple",middle,(y-b)**2+(z-c)**2<=disk*disk)
    prove("outer offsets",wall+[x>=H],And(Abs(x-H)<=d,Abs(x-L)<=d,
          Abs(x-L)<=high(T,d-T)))
    for target in (H,L):
        prove("high triple",wall+[x>D(".3")],Or(Abs(x-target)<=d,Abs(x-target)<=D(".3")))
    # A unique midpoint must agree in sign with this triple. The other
    # two coordinates are at least .37 and one edge coordinate is zero.
    prove("circumradius",[x>D(".3"),y>D(".37")],(H+x)**2+y*y>Q(3,4))
    prove("negative large sign",[x>D(".37")],(H+x)**2>Q(3,4))
    prove("negative face",[x>D(".4"),y>D(".277")],
          And((H+x)**2>Q(3,4),x*x+(H+y)**2>Q(3,4)))
    for a,b,c in ((H,L,L),(L,H,L),(L,L,H)):
        prove("split",ordered+[x>D(".4"),x<=H,y>D(".277"),y<=D(".4"),norm>x],
              (x-a)**2+(y-b)**2+(z-c)**2<=H*H)


def small():
    # All four joins have length <=1. Their two unmixed joins go
    # through the origin and the leading face. Bound the four others.
    box = [inside(x,0,H),inside(y,0,x),inside(z,0,x)]
    prove("joins",box+[joins<=H*H,Or(x<=D(".4"),(H-x)**2+y*y>chord**2)],And(norm<=H*H,y<D(".19"),z<D(".19")))
    for i in (-1,1):
        for j in (-1,1):
            prove("mixed midpoint",box+[joins<=H*H],
                  (x-H/2)**2+(y-i*H/2)**2+(z-j*H/2)**2<=H*H)
    prove("misses",box,And(((x-H)**2+y*y+(z-H)**2>H*H)==(norm>x+z-H/2),
          (x*x+(y-H)**2+z*z>H*H)==(norm>y),(x*x+y*y+(z-H)**2>H*H)==(norm>z)))
    # Small relay with negative second coordinate. For positive sign
    # the existing shifted.py integer subdivision uses W and A.
    neg = box+[norm>y,norm>z,norm>x+z-H/2,norm>x+y-H/2,(H-x)**2+y*y>chord**2]
    prove("negative relay",neg,joins<=H*H)
    prove("positive relay",box+[inside(t,-z,z)],(D(".2")-t)**2<=(D(".2")+z)**2)
    prove("small face chord",box+[x>=D(".4"),y<=D(".277")],
          (H-x)**2+high(y-D(".175"),0)**2<=chord**2)
    prove("narrow line",wall+[x>=H,inside(y,0,D(".277"))],
          And(Abs(x-L)<=high(T,d-T),high(y-D(".186"),0)<=D(".091"),
              T*T+D(".091")**2<=chord**2))


def relay():
    # Here x is the leading coordinate, y,z are absolute values.
    box = wall+[x>H,inside(y,0,x),inside(z,0,x)]
    prove("negative y",box+[(H+y)**2+z*z<=Q(3,4)],And(y<D(".367"),Or(z<H,y<=D(".3"))))
    prove("two disks",box+[y<D(".367"),z<H,(H-y)**2+z*z>disk**2,
          y*y+(H-z)**2>disk**2],y<D(".186"))
    prove("strong chord",wall+[x>=D(".7"),inside(y,D(".46"),L)],
          And(inside(x-H,D(".2"),d),(x-L)**2+(y-L)**2<H*H))
    prove("medium chord",box+[x<=D(".7"),inside(y,D(".46"),L)],
          (x-L)**2+(y-L)**2<=chord**2)
    prove("last disk",box+[inside(y,D(".46"),L),inside(z,D(".13"),H)],
          (y-L)**2+(H-z)**2<=shifted**2)
    prove("height",box+[z<H,y<D(".46"),y*y+(H-z)**2>disk**2,
          Or(y<D(".186"),(y-L)**2+(H-z)**2>shifted**2)],z<D(".216"))
    # check.cpp sorts the first row as (a*b,s*b,t).
    prove("first two angles",[a>=s,s>=0,b>=0,t>=0,s*b>=t,
          a*a+s*s==1,b*b+t*t==1,p*(1+a)==s,q*(1+b)==t],
          And(inside(p,0,H),inside(q,0,H)))
    prove("large vertical",[x>=D(".996"),x*x+s*s==1,s>=0,y>=s,z>=0,2*z<=s*s],
          And(s<D(".09"),4*s*s*(D(".4")**2+D(".14")**2)<=(y-2*z)**2))
    prove("shifted frame",[(x-T)**2<=Q(3,4), (y-T)**2<=Q(3,4), (z-H)**2<=Q(3,4),
          x*x+y*y+z*z<=Q(3,4), (y+H)**2<=Q(3,4)],
          And(x>=-D(".7661"),inside(y,-D(".7661"),D(".3661")),
              inside(z,-D(".3661"),D(".8661"))))


def mixed():
    prove("two lines",wall+[x>D(".4"),inside(y,D(".277"),L)],
          And(Abs(x-L)<=D(".4"),Or(Abs(x-L)<=D(".2"),Abs(x-L)<=d-T),
              inside(y-D(".186"),0,D(".414")),
              (y-D(".186"))-D(".414")==y-L))
    prove("both centres",[Abs(u)<=D(".2"),Abs(v)<=D(".414")],u*u+v*v<=H*H)
    prove("frame",ordered+[x>D(".4"),y>D(".277"),z<=H,Or(y<H,z<=D(".3"))],
          And(inside(x-H,-T,H),inside(y-H,-D(".223"),x-H),z<=H+(y-H),
              Or(y-H<0,z<=D(".3"))))
    prove("fork normal",[a+T*x+T*y+H*z>H,a+T*x+L*z<=H,
          a+T*y+L*z<=H,a+T*x+T*y-H*z<=H],And(x>z,y>z,z>0))
    prove("vertical sign",[inside(z,-H,H),z<=-D(".2")],
          Abs(z+D(".2"))<=D(".3"))
    prove("middle vertex",wall+[x>D(".37")],
          And(Abs(x-H)<=d,x-H>=-D(".13"),Or(Abs(x-L)<=d,Abs(x-L)<=D(".23"))))
    prove("shield heights",[inside(z,-D(".2"),H)],And(0<=L-z,0<=z+D(".2"),
          L-z+z+D(".2")==D(".8")))
    prove("interpolate",[inside(t,0,T)],And(inside(10*t,0,1),10*t*L+(1-10*t)*H==H+t))


def cases():
    # Sort the centre. F is the leading face, E its first midpoint.
    # W records at least one of the associated shifts and full the triple
    # at the positive corner. Only the single-midpoint case enters.
    F,E,W,full,incident,any_face,segment = Bools("F E W full incident any_face segment")
    small_centre = Or(x<=D(".4"),y<=D(".277"))
    # Ordered.central, four_points (rotated by 45 degrees) and the
    # small transverse disk put an edge on F in the small-centre range.
    prove("diamond coordinates",ordered+[y+z<=H],And(0<=y-z,y-z<=H,0<=y+z,y+z<=H))
    local = ordered+[
        Or(F,W), Implies(E,incident), Implies(F,any_face),
        Implies(x<=H,incident), Implies(And(x>=H,y+z<=H),incident),
        Implies(And(x>=H,y<=D(".277"),y+z>H),E),
        # The ball and disk exclusions in order().
        Implies(Not(F),norm>x),
        Implies(And(Not(F),x>=H),y*y+z*z>disk*disk),
        Implies(And(Not(F),x<=D(".4")),And(E,full)),
        Implies(And(Not(small_centre),x<=H),E),
        Implies(And(Not(small_centre),x>=H,Not(E)),And(y>D(".37"),z>D(".3"),full)),
        Implies(z>=H,full)]
    # A triple with y>.37,z>.3 forces the unique midpoint to use
    # two positive signs, so the tile has a complete endpoint.
    ordered_edge = local+[Not(And(full,E)),Not(And(full,y>D(".37"),z>D(".3")))]
    prove("low assignment",ordered_edge+[small_centre],And(F,incident))
    prove("leading edge",ordered_edge+[Not(small_centre)],And(E,z<H))
    # With no face witness the narrow chords, Good.both or the
    # shifted chord at y>=.6 give the following two alternatives.
    prove("choice of shift",ordered_edge+[Not(small_centre),
          Implies(And(F,y<=L),Or(segment,W)),Implies(y>=L,W),Not(segment)],
          And(E,W,x>D(".4"),y>D(".277"),z<H))
    # Relay assumes both shifts of its sole midpoint are absent, so a
    # positive triple at that endpoint is impossible for the same reason.
    prove("relay ordering",local+[Not(And(E,W)),
          Not(And(full,y>D(".37"),z>D(".3"))),Implies(And(full,E),W)],F)
    # Test all sign patterns on the two ends in the no-face case. At
    # least one missing sibling is needed separately on each end.
    plus,minus,px,py,mx,my = Bools("plus minus px py mx my")
    prove("fork coverage",[Or(plus,minus),Not(And(plus,px,py)),Not(And(minus,mx,my)),
          Not(And(Not(plus),minus,px,py)),Not(And(Not(minus),plus,mx,my))],
          And(Or(Not(px),Not(py)),Or(Not(mx),Not(my))))


if __name__ == "__main__":
    order()
    small()
    relay()
    mixed()
    cases()
    print(f"PASS {rules.count} assignment and propagation centre estimates")
