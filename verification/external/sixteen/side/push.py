from subprocess import run
import sys
from itertools import product
F=sorted(p for p in product((-500,0,500),repeat=3) if p.count(0)==2)
base=[(500,0,500),(500,0,-500),(500,-500,0),(600,600,500),(600,600,-500)]+[f for f in F if f!=(500,0,0)]
def cov(s,t):
    return [(x,s*y,t*z) for x,y,z in [(500,500,500),(500,775,500),(775,500,500),(500,500,775),(600,600,500),(600,500,600),(500,600,600),(775,775,500),(775,500,775),(500,775,775)]]
def wing(t,u):
    return [(500,p,t*500)for p in [0,200*u]]+[(500,p,t*600)for p in [0,200*u]]+[(600,p,t*500)for p in [0,200*u]]
def cross():
    return [(x,y,z) for x,y in [(500,-500),(600,-500),(500,-600)]
                     for z in (-200,0,200)] + [(500,-680,0),(680,-500,0)]
near=[(500,500,-500),(600,500,-600),(500,600,-600),(600,600,-500),
      (0,500,-500),(0,500,-660),(0,660,-500),(200,600,-500),(200,500,-600),
      (620,500,-500)]
avoid=list(dict.fromkeys(base+cross()+wing(-1,-1)+wing(-1,1)+
             [(500,0,-680),(680,0,-500)]+cov(1,1)+cov(-1,1)+near+
             [(600,-600,-500),(600,-500,-600)]))

def calls():
    ps = [(600,200,500),(550,200,500)]
    for v in (600,550):
        pts = avoid+[(550,0,-500)]+[(v,0,500)]
        yield v, list(ps), pts
        ps.append((v,0,500))


if __name__ == "__main__":
    for v,ps,pts in calls():
        data=' '.join(map(str,[0,len(ps),len(pts)]+[x for p in ps+pts for x in p]))+'\n'
        r=run([sys.argv[1]],input=data,text=True,capture_output=True,check=True)
        print(v,r.stdout.strip(),flush=True)
        if not r.stdout.startswith('1 '): raise ValueError('test not resolved')
