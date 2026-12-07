"""Exact external raw literal agrees with the authored Lean arm cases."""
from hashlib import sha256
from pathlib import Path
import re
root=Path(__file__).parent
native=(root.parent/'machine.tm').read_bytes()
assert sha256(native).hexdigest()=='c9df397656c6d039e845a7dc8735679b048ab2da8c00f017cbef7785e59aa224'
p=(root/'Stair13'/'Literal.lean').read_text()
v=p.split('def nativeTable')[1].split('def native :')[0]
T=[['---']*3 for _ in range(13)]
marks=[]
for q,b,w,d,j,bp in re.findall(r'\| (\d+), (\d+) => some ⟨(\d+), \.(left|right), some (\d+), (true|false)⟩',v):
 q,b=int(q),int(b)
 assert T[q][b]=='---'
 T[q][b]=w+d[0].upper()+j
 if bp=='true':marks.append((q,b,T[q][b]))
assert marks==[(1,0,'2L6')]
a=('entry=0\n'+''.join(str(q)+' '+' '.join(row)+'\n' for q,row in enumerate(T))).encode()
assert a==native
print('exact external literal matched all Lean cases, 36 arms and sole marked 2L6')
loader='_'.join(''.join(a if a=='---' else a[:2]+chr(65+int(a[2:])) for a in row) for row in T)
assert (root.parent/'loader.txt').read_text()==loader+'\n'
assert (root.parent/'events.tsv').read_text()=='state\tread\tlabel\n1\t0\tbeep\n'
