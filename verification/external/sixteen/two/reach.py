"""A common forced point on the double owner in rows 3,4,7,8,15,16,17,18."""
from itertools import product
from subprocess import run
import sys
inside=[(500,500,0),(500,0,500)]
outside=[(600,500,500),(600,-500,500),(600,500,-500),(500,500,500)]
outside.extend((x,200,-500) for x in [500,600])
outside.extend((x,-500,200) for x in [500,600])
outside.extend(p for p in product((-500,0,500),repeat=3)
               if p.count(0) in (1,2) and p not in inside+[(500,0,0)])
outside.append((520,0,-250))
def verify(program):
    data=[30,len(outside),*[x for q in inside+outside for x in q]]
    st=run([program],check=True,text=True,input=' '.join(map(str,data))+'\n',stdout=-1).stdout
    print('Forced reach',st.strip(),flush=True)
    if st.split()[0]!='1':raise ValueError('unresolved')
if __name__=='__main__':verify(sys.argv[1]if len(sys.argv)>1 else './check1')
