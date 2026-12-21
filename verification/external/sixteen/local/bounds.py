"""Continuous preconditions of the multi-midpoint, relay and reach tests."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / 'six-deletions'))
from z3 import Abs, And, If, Or, Q, Reals, RealVal
import rules
from rules import H, high, inside, low, prove

D = RealVal

C = D('.6')
R = D('.393')**2
T = D('.437')**2
rad = Q(3,4)


def inclusion(x,y,z,d,e,f):
    """Any one of the ball, inner box or transverse disks suffices."""
    u = [x,y,z]
    w = [d,e,f]
    tests = [x*x+y*y+z*z<=H*H]
    for i in range(3):
        j,k = (i+1)%3,(i+2)%3
        r = u[j]*u[j]+u[k]*u[k]
        tests.extend([And(Abs(u[i])<=w[i],r<=R),
                      And(Abs(u[i])<=high(D('.1'),w[i]-D('.1')),r<=T),
                      And(Abs(u[i])<=D('.3'),Abs(u[j])<=w[j],Abs(u[k])<=w[k])])
    return Or(*tests)


def edges():
    x,y,z,u,v,d,e,f = Reals("x y z u v d e f")
    order = [x>=y,y>=Abs(z)]
    small = order+[x<=H,(x-H)**2+y*y+z*z>H*H,y<=D('.4')]
    prove("inner triple",small,And(y>Q(1,3),Abs(z)>D('.282'),
          (x-C)**2+(y-C)**2+(C-Abs(z))**2<H*H))
    prove("outer face disk",order+[y*y+z*z>R],y>D('.277'))
    prove("wrong first sign", [x>D('.4')],(x+H)**2>rad)
    prove("wrong second sign", [x>=H,y>D('.277')],
          And(x*x+(y+H)**2>rad,(y+C)**2>rad))
    prove("missing transverse pair",[inside(y,D('.277'),D('.4')),D('.25')<Abs(z),Abs(z)<=y],
          And((y-H)**2+(C-Abs(z))**2<T,(y-C)**2+(H-Abs(z))**2<T,
              (y-D('.58'))**2+(H-Abs(z))**2<R))
    prove("far shift interval",[x>H,x<=H+d,d<=H,inside(y,D('.277'),D('.4')),Abs(z)<=y],
          And(inside(x-H,0,d),inside(y-H,D('-.223'),D('-.1')),Abs(z)<=H+(y-H)))
    prove("bridge extra",[x>0,y>0,x*x+y*y<=1,u*u+v*v<=1],
          2-(x-y)**2>u*u+v*v)
    # A signed unit normal r with positive first entries consumes
    # less than one of the squared length of (1,-1,0).
    prove("axis contraction",[d>=0,e>=0,d*d+e*e==1],
          And(d+e>=1,d+e<=D('1.415')))
    prove("inside at height",[Abs(x)<=D('.2'),Abs(y)<=D('.4')],x*x+y*y<H*H)


def face():
    x,y,z,a,b,d,w,t = Reals("x y z a b d w t")
    # Earlier centre checks prove |y|<.46, |z|<=.5. The signed case
    # y<0 uses the missed opposite midpoint and either perpendicular one.
    prove("negative axial", [y<=0,(H-y)**2+z*z<=rad],y>D('-.367'))
    prove("opposite and perpendicular", [inside(y,D('-.367'),0),Abs(z)<=H,
          (H+y)**2+z*z>R,y*y+(H-Abs(z))**2>R], y>D('-.186'))
    prove("single face height", [inside(y,D('-.186'),D('.46')),Abs(z)<=H,
          y*y+(H-Abs(z))**2>R,(C-y)**2+(H-Abs(z))**2>T],Abs(z)<D('.216'))
    prove("ordinary disk from ball",[inside(x,D('.4'),H),a*a+b*b<=R],
          (x-H)**2+a*a+b*b<=H*H)
    prove("strong disk from ball",[inside(x,D('.4'),H),a*a+b*b<=T],
          (x-C)**2+a*a+b*b<=H*H)
    prove("translated outward",[inside(d,D('.13'),H),inside(x,H,H+d)],
          And(Abs(x-H)<=d,Abs(x-C)<=high(D('.1'),d-D('.1'))))
    prove("fixed pair spacing",[inside(y,0,D('.46'))],
          Or(And(y<=D('.2'),inside(y,-D('.2'),D('.2'))),
             And(inside(y,D('.2'),C),C-y<=D('.4'))))
    prove("chord pair",[a<=0,0<=b,b-a>=D('.414'),inside(y,0,D('.4'))],
          Or(inside(-y,a,b),inside(D('.4')-y,a,b)))
    prove("face test endpoints",[inside(t,-D('.2'),D('.2'))],
          And(inside((t+D('.2'))/D('.4'),0,1),t==-D('.2')+D('.4')*((t+D('.2'))/D('.4'))))
    prove("zero forced rectangle",[inside(x,H,1),inside(y,H,D('.867')),Abs(z)<=D('.3')],
          (y-D('.66'))**2+z*z<R)
    prove("far wall reach",[inside(y,D('.37'),D('.5')),Abs(z)<=D('.3')],
          (C-y)**2+z*z<R)
    prove("cross hull", [inside(t,0,D('.275'))],
          D('.524')-D('.93')*t <= D('.524')-(D('.524')-D('.275'))*t/D('.275'))
    prove("cross triangle", [inside(t,D('.196'),H),a>=0,
          D('.304')*a<=D('.275')*(t-D('.196'))],
          Or(And(t==D('.196'),a==0),And(t>D('.196'),
             inside(a*D('.304')/(t-D('.196')),0,D('.275')))))


def reaches():
    x,y,z,d,e,f,a,u,v,t,h,k = Reals("x y z d e f a u v t h k")
    margins = [inside(m,D('.13'),H) for m in (d,e,f)]
    box = margins+[x<=H+d,y<=H+e,z<=H+f]
    # The three componentwise differences are largest if all the
    # coordinates of the mark are .6 on the inner side of the box.
    for mark in ((H,C,C),(C,H,C),(C,C,H)):
        b = box+[x>=D('.37'),y>=D('.37'),z>=D('.3')]
        prove("whole triple",b,Or(inclusion(x-mark[0],y-mark[1],z-mark[2],d,e,f),
              And(Abs(x-mark[0])<=d,Abs(y-mark[1])<=e,Abs(z-mark[2])<=f)))
    prove("reach cutoff",box+[x>=D('.37'),Abs(x-D('.68'))>d],x-H<D('.18')-d)
    prove("grouped radial",[(z-C)**2<=rad,z*z<=rad],inside(z,D('-.267'),D('.867')))
    prove("grouped high",box+[z>=H,z<=D('.867'),x>=D('.37'),y>=D('.37')],
          Or(inclusion(x-H,y-H,z-D('.62'),d,e,f),
             And(Abs(x-H)<=d,Abs(y-H)<=e,Abs(z-D('.62'))<=f)))
    prove("grouped high asymmetric",box+[z>=H,z<=D('.867'),x>=H,y>=D('.3')],
          inclusion(x-H,y-H,z-D('.62'),d,e,f))
    prove("negative end",[inside(z,D('-.267'),D('.1')),inside(x,D('.37'),H+D('.13'))],
          (x-C)**2+(z+D('.2'))**2<R)
    prove("negative reach",[inside(z,D('-.267'),D('.24')),x>=D('.37'),
          (x-C)**2+(z-C)**2<=rad,x<D('.55')],(x-D('.68'))**2+z*z<R)
    for length,shift,top,width,chord in ((820,100,520,200,828),(620,180,380,240,650)):
        l,r,m,w,c = [Q(i,1000) for i in (length,shift,top,width,chord)]
        prove("oblique chord", [inside(t,D('.3'),m),inside(h,D('-.13'),0)],
              And(l*l+r*r<c*c,(t*r-l*h)**2<=w*w*(l*l+r*r),
                  t*l+h*r>0,t*l+h*r<l*l+r*r))
        prove("shifted chord",[inside(t,D('.3'),D('.52'))],(t*r)**2<D('.2')**2*(l*l+r*r))
        prove("projection cutoff", [inside(k,0,D('.3'))],
              k*k+r*r<R)
        prove("last projection", [inside(t,0,l)],
              4*(1-t)**2>(D('2.415')+t/2)**2*((l-t)**2+r*r))
    # Arc-normal centre ranges used in shapeFar.cpp.
    prove("arc patch", [Abs(y)<=D('.37'),inside(Abs(z),D('.37'),H)],
          y*y+(H-Abs(z))**2<=R)
    prove("arc lower", [(y-H)**2<=rad],y>=D('-.3661'))


def main():
    edges()
    face()
    reaches()
    print("PASS",rules.count,"edge, face, bridge and reach estimates")


if __name__=='__main__':
    main()
