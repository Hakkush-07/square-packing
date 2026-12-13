"""Exclude the two-face tile in rows 7,8,17,18 using the preceding reach test."""
from itertools import product
from subprocess import run
import sys
inside=[(0,-500,-500),(0,0,-500)]
outside=[p for p in product((-500,0,500),repeat=3)
               if p.count(0) in (1,2) and p not in inside+[(0,500,0)]]
for t in [-200,200]:
    for x,z in [(500,-500),(600,-500),(500,-600)]:
        outside.extend([(x,t,z),(-x,t,z),(t,x,z)])
outside.append((520,0,-250))
def verify(program):
    data=[36,len(outside),*[a for x,y,z in inside+outside for a in (y,x,z)]]
    st=run([program],check=True,text=True,input=' '.join(map(str,data))+'\n',stdout=-1).stdout
    print('Rows 7,8,17,18',st.strip(),flush=True)
    if st.split()[0]!='1':raise ValueError('unresolved')
if __name__=='__main__':verify(sys.argv[1]if len(sys.argv)>1 else './check1')
