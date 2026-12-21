"""Check signed views and the actual forbidden arrays of five C++ searches.

This separate build replaces the orientation traversal by a dump of its
arguments. All setup code and mode loops come from the production sources.
"""
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

ROOT = Path(__file__).resolve().parent
F, E = (500,0,0), (500,500,0)
A,B,C,D = (500,500,200),(500,-500,200),(500,200,-500),(500,-200,-500)
WP,WM = (600,600,500),(600,600,-500)
faces = {p for p in product((-500,0,500),repeat=3) if p.count(0)==2}
edges = {p for p in product((-500,0,500),repeat=3) if p.count(0)==1}
shifts = {p for p in product((-600,-500,500,600),repeat=3) if sum(map(abs,p))==1700}


def sign(v,i):
    return 1 if v & (1<<i) else -1


def views():
    # Apply the corner signs after the view permutation, then order axes
    # as third i j, j, i. Check the labels including those across both flips.
    for perm,flip,v,(i,j) in product(permutations(range(3)),range(8),range(8),
                                     permutations(range(3),2)):
        k = 3-i-j
        axes = [perm[d] for d in (k,j,i)]

        def corner(w):
            return flip ^ sum(((w>>a)&1)<<perm[a] for a in range(3))

        def read(w,sizes):
            return tuple(sign(corner(v),b)*sign(corner(w),b)*sizes[b] for b in axes)

        def fifth(w,d,t=200):
            return read(w,[t if l==perm[d] else 500 for l in range(3)])

        u,o = v^(1<<i),v^(1<<j)
        assert read(v,[500 if l==perm[k] else 0 for l in range(3)])==F
        assert fifth(v,i,0)==E
        assert (fifth(v,i),fifth(o,i),fifth(u,j),fifth(u^(1<<j),j))==(A,B,C,D)
        for w,p in ((v,WP),(u,WM)):
            assert read(w,[500 if l==perm[i] else 600 for l in range(3)])==p
        assert {read(u,[500 if l==perm[d] else 600 for l in range(3)])
                for d in (k,j)}=={(500,600,-600),(600,500,-600)}


def dump(src):
    source = ROOT/(src+".cpp")
    code = source.read_text()
    entry = "check_signs<Problem>();"
    assert code.count(entry)==1
    code = code.replace(entry, r"""
      printf("array");
      for(int row=0; row<n; row++)
        for (auto x : {pts[row].x,pts[row].y,pts[row].z}) {
          if (x%(K/1000)) abort();
          printf(" %lld", (long long)(x/(K/1000)));
        }
      printf("\n");
    """)
    with TemporaryDirectory() as folder:
        exe = Path(folder)/"points"
        subprocess.run([os.getenv("CXX","c++"),"-std=c++17","-x","c++",
                        "-I",source.parent,"-","-o",exe],input=code,text=True,check=True)
        lines = subprocess.check_output([exe],text=True).splitlines()
    return [[tuple(map(int,x)) for x in zip(*[iter(line.split()[1:])]*3)]
            for line in lines if line.startswith("array ")]


def absolute(data,origin,flip=False):
    assert 1<=len(data)<=64
    return {(x+origin[0],y+origin[1],-z if flip else z) for x,y,z in data}


def wing(p,m):
    return all(abs(x)<=200 if not y else 500<=x*(y//500)<=600 for x,y in zip(p,m)) and \
           any(y and x==y for x,y in zip(p,m))


def corner(p):
    x,y,z = p
    return min(x,y,abs(z))==500 and max(x,y,abs(z))<=775


def relay():
    base = (edges-{E}) | (faces-{F}) | {A,WP,WM}
    near,four,far = dump("propagation/relay")
    assert absolute(four,F)<=base|{B,C,D}
    for p in absolute(near,F)-base:
        assert corner(p) or wing(p,(500,-500,0)) or wing(p,(500,0,500)),p
    for p in absolute(far,F)-base-{C}:
        x,y,z = p
        hull = y==500 and 500<=x<=775 and z<=500 and 275*(z-200)>=300*(x-500)
        assert corner(p) or wing(p,(500,-500,0)) or hull,p
    sibling = [(500,600,-600),(600,500,-600)]
    passes = dump("propagation/propagateW")
    assert len(passes)==2
    for case,w in zip(passes,sibling):
        assert absolute(case,E,True)<=(base-{WM})|{B,C,D,w}
    passes = dump("propagation/eff")
    assert len(passes)==2
    for n,(case,second) in enumerate(zip(passes,[(0,0,-500),(0,-500,0)])):
        excluded = (edges-{E}) | (faces-{F,second}) | shifts
        if n:
            # Midpoint of the segment excluded by the second implication.
            excluded.add((250,0,500))
        for p in absolute(case,E)-excluded:
            assert wing(p,(500,0,-500)),p


def assignment():
    fork, = dump("assignment/fork")
    assert absolute(fork,E)<=(edges-{E}) | faces | {WP}
    it = iter(dump("assignment/mixed"))
    vertices = [(500,500),(500,600),(600,500)]
    for mode,face in enumerate([F,(0,500,0),(0,0,500),(0,0,-500)]):
        forbidden = (edges-{E}) | (faces-{face})
        if mode==0:
            forbidden |= {(x,y,z) for x,y in [(500,175),(600,186)] for z in (500,-500)}
        for test in range(0 if mode==0 else -1,10 if mode==0 else 6):
            for w in ((500,600,600),(600,500,600)):
                miss = absolute(next(it),E)
                ok = forbidden | {w}
                if 0<=test<6:
                    x,y = vertices[test//2]
                    ok.add((x,y,200 if test%2 else -200))
                if test>=6:
                    t = 80 if test<8 else 20
                    ok.add((500,500+t,500) if test%2 else (500+t,500,500))
                    ok |= {p for p in miss if p[2]==-500 and corner(p)}
                assert miss<=ok,(mode,test,w,miss-ok)
    assert next(it,None) is None


if __name__ == "__main__":
    views()
    relay()
    assignment()
    print("PASS 2304 signed views, 7 propagation and 63 assignment arrays")
