"""Inspect the actual root problems produced by the standalone C++ searches.

Instrument a temporary copy at the entrance to the recursive search. The
unmodified programs run separately in verify.sh. All coordinates returned
here are integral thousandths, in the coordinate system of the checker.
"""
from functools import lru_cache
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ENTRY = 'void visit(I a,I b,I g,int sx,int sy,int e,int depth=0){'
EXTRA = {
    'satellite': 'for (P p:req) dump(p);',
    'adjacent': 'dump(::e); dump(other);',
    'adjextra': 'for (P p:pres) dump(p);',
    'bridgeT': 'for (P p:pres) dump(p);',
    'rays': 'for (P p:given) dump(p);',
    'isolated': 'for (P p:given) dump(p);',
    'shiftedside': 'for (P p:given) dump(p);',
    'upper19': 'for (int i=0;i<cnt;i++) dump(prescribed[i]);',
}
TRACE = r"""
  static_assert(K % 1000 == 0);
  auto dump = [](P p) {
    for(auto x:{p.x,p.y,p.z}) {
      if(x%(K/1000)) abort();
      fprintf(stderr," %lld",(long long)(x/(K/1000)));
    }
  };
  fprintf(stderr,"@ %d %d %d %d",sx,sy,e,n);
  for(int i=0;i<n;i++) dump(pts[i]);
  EXTRA
  fprintf(stderr,"\n");
  return;
"""


@lru_cache(None)
def roots(name):
    source = ROOT / (name + '.cpp')
    code = source.read_text()
    assert code.count(ENTRY) == 1
    trace = TRACE.replace('EXTRA', EXTRA.get(source.stem, ''))
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'inspect'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-x', 'c++',
                        '-o', exe, '-'], text=True, check=True,
                       input=code.replace(ENTRY, ENTRY+trace))
        result = subprocess.run([exe], capture_output=True, text=True, check=True)
    data = []
    signs = set()
    for line in result.stderr.splitlines():
        header, *fields = line.split()
        assert header == '@'
        x,y,z,n,*coords = map(int, fields)
        assert len(coords)%3 == 0 and 0 < n <= len(coords)//3
        points = tuple(zip(coords[::3],coords[1::3],coords[2::3]))
        entry = points[:n], points[n:]
        if not signs:
            data.append(entry)
        assert entry == data[-1] and (x,y,z) not in signs
        signs.add((x,y,z))
        if signs == set(product((-1,1),repeat=3)):
            signs.clear()
    assert data and not signs, name
    return data
