"""Integer verifications used by the WWW tile proof. Python 3.8 or newer."""
from math import isqrt
H=10**7
def hi(a,b): return -((-a)//b)
def mag(a,b): return max(abs(a),abs(b))
def low(a,b): return max(a,-b,0)
def CS(a):
 return (H*H-a*a)*H//(H*H+a*a),2*a*H*H//(H*H+a*a)
def check1(lo,up):
    # parameters are tangents of half angles. All three angles lie in [0,pi/2].
    (AA,b),(UU,v),(CC,s)=map(CS,lo)
    (a,BB),(u,VV),(c,SS)=map(CS,up)
    A,B,U,V,C,S=AA+1,BB+1,UU+1,VV+1,CC+1,SS+1
    for e in [-1,1]:
        bv,bV=sorted((e*b*v*H,e*B*V*H))
        bu,bU=sorted((e*b*u*H,e*B*U*H))
        qu=A*S*H+mag(a*c*u+bv,A*C*U+bV)+mag(a*c*v-bU,A*C*V-bu)
        if 100*qu<=152*H**3: continue
        av,aV=sorted((e*a*v*H,e*A*V*H))
        au,aU=sorted((e*a*u*H,e*A*U*H))
        qz=b*s*H+low(b*c*u-aV,B*C*U-av)+low(b*c*v+au,B*C*V+aU)
        if 1000*(u+v)*H**3-1000*A*(2*H**3-qz)-480*B*H**3-1300*S*U*V*H<0:
            return False
    return True
def verify(test,lo,up):
    if test(lo,up):return 1
    k=max(range(len(lo)),key=lambda i:up[i]-lo[i])
    m=(lo[k]+up[k])//2
    if m<=lo[k]:raise ArithmeticError((lo,up))
    t,u=up.copy(),lo.copy(); t[k],u[k]=m,m
    return verify(test,lo,t)+verify(test,u,up)
print('chord',verify(check1,[0]*3,[H]*3))
