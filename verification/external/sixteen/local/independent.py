"""Check the 194 lists by constructing them in the opposite order.

Start with all edges that contribute to *both* incident faces. Assign
the other edges to centres before splitting the first set into groups
and arrows. All tables in this construction are literal incidence data.
"""
from itertools import combinations, permutations, product
from collections import Counter

E = [set(map(int,p)) for p in "01 02 04 13 15 23 26 37 45 46 57 67".split()]
V = [set(map(int,p)) for p in "0246 1357 0145 2367 0123 4567".split()]
B = [set(x) for x in [(1,2,6,9),(3,4,7,10),(0,2,4,8),
                       (5,6,7,11),(0,1,3,5),(8,9,10,11)]]
F = set(range(6))
R = set(range(12)) - {7,10}
assert all(B[j]=={i for i,ends in enumerate(E) if ends<=V[j]} for j in F)

def swap(t):
    s,a,u,p,h,_ = t
    vx = [0,1,4,5,2,3,6,7]
    fx = [0,1,4,5,2,3]
    ex = [0,2,1,4,3,8,9,10,5,6,7,11]
    return (tuple(sorted(vx[v] for v in s)),tuple(sorted(ex[i] for i in a)),
            tuple(sorted((ex[i],fx[j]) for i,j in u)),
            tuple(sorted((ex[i],*sorted([fx[j],fx[l]])) for i,j,l in p)),
            tuple(sorted((ex[i],vx[v]) for i,v in h)),1)

def presentations():
    for a in (0,1):
        for other in combinations([0,2,4,6],2+a):
            s={1,*other}
            allowable=[i for i in R if E[i]&s]
            for k in range(3-a):
                for subset in combinations(allowable,5+3*a+k):
                    w=set(subset)
                    left=R-w
                    need=[5-len(V[j]-s)-len(B[j]&w) for j in range(6)]
                    if need[1] or not set(need)<={0,1}:continue
                    f=[j for j in F if need[j]]
                    if len(f)!=5-3*a-2*k:continue
                    for es in permutations(left,len(f)):
                        if any(e not in B[j] for e,j in zip(es,f)):continue
                        u=tuple(sorted(zip(es,f)))
                        paired=sorted(left-set(es))
                        for js in permutations(F-{1}-set(f),2*k):
                            if any(j>l for j,l in zip(js[::2],js[1::2])):continue
                            centre=F-{1}-set(f)-set(js)
                            if a and {j//2 for j in centre}!={0,1,2}:continue
                            p=tuple(zip(paired,js[::2],js[1::2]))
                            for h in range((4-k)//2+1):
                                for ge in combinations(sorted(w),h):
                                    arrows=w-set(ge)
                                    if any(E[i].isdisjoint(E[t]) for j in f
                                           for i,t in combinations(B[j]&arrows,2)):continue
                                    for gr in product(*(s&E[i] for i in ge)):
                                        if len(set(gr))!=h:continue
                                        targets=s-set(gr)
                                        if any(not E[i]&targets for i in arrows):continue
                                        if any(sum(v in E[i] for i in arrows)==3 and
                                               all(len(s&e)<2 for e in E if v in e)
                                               for v in targets):continue
                                        t=(tuple(sorted(s)),tuple(sorted(arrows)),u,p,tuple(zip(ge,gr)),1)
                                        yield min(t,swap(t))

if __name__=='__main__':
    if not __debug__:raise ValueError("Run with assertions enabled.")
    import enum3
    observed=set(presentations())
    expected={t for (a,b,k,h),L in enum3.opts() if b for t in L if t[-1]==1}
    assert observed==expected, (len(observed-expected),len(expected-observed))
    counts=Counter(len(t[3]) for t in observed)
    assert len(observed)==194 and counts[0]==22
    print('Independent enumeration agrees on all 194 canonical lists.',sorted(counts.items()))
