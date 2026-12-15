"""Finite visible-trace lower bound for the published literal chart."""
from hashlib import sha256
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
chart=(HERE/"table.txt").read_text(encoding="ascii")
marks=(HERE/"marked.tsv").read_text(encoding="ascii")
assert sha256(chart.encode()).hexdigest()=="e271d19f765bc23061e98b2473a35aea39276feceeae8018984d1a416f47b22a"
assert marks=="state\tread\tlabel\n1\t0\tbeep\n"
header,*rows=chart.splitlines()
assert header=="entry=0" and len(rows)==11
T={}
for q,row in enumerate(rows):
    i,*slots=row.split()
    assert int(i)==q and len(slots)==7
    for r,s in enumerate(slots):
        if s!="---":
            w,d,z=re.fullmatch(r"([0-6])([EWNS])(\d+)",s).groups()
            T[q,r]=int(w),d,int(z),(q,r)==(1,0)
assert len(T)==34
D={"E":(1,0),"W":(-1,0),"N":(0,1),"S":(0,-1)}
b={};x=y=q=0;trace=[]
for i in range(737):
    r=b.get((x,y),0);w,d,q,m=T[q,r]
    trace.append((r,(w,d,m)))
    if w:b[x,y]=w
    else:b.pop((x,y),None)
    dx,dy=D[d];x+=dx;y+=dy

cliques=((7,13,19,20,37,50,53),(16,18,59,73,160,575,586),
         (14,21,55,99,130,605),(2,22),(152,157,191,577,579,736),
         (15,25,54,68),(159,))

def disagreement(i,j):
    for k in range(2):
        r,a=trace[i+k];s,c=trace[j+k]
        if r!=s:return None
        if a!=c:return k
    return None

pairs=0
for r,L in enumerate(cliques):
    for i,x in enumerate(L):
        assert trace[x][0]==r
        for y in L[:i]:
            assert disagreement(x,y) in (0,1)
            pairs+=1
assert pairs==79 and sum(map(len,cliques))==33

def see(i,r,w,d):
    assert trace[i]==(r,(w,d,False))
for i in (159,204):see(i,6,1,"N")
for i in (144,593):see(i,0,0,"E")
for i in (17,145,205):see(i,0,0,"S")
see(160,1,6,"S");see(594,1,1,"S")
assert [trace[i][1] for i in cliques[0]].count((0,"E",False))==1
assert [trace[i][1] for i in cliques[0]].count((0,"S",False))==2
assert disagreement(17,145)==disagreement(17,205)==1
print("737 exact visible moves; 79 pair conflicts force 33; saturation forces 34")
