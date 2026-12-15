#!/usr/bin/env python3
from pathlib import Path

def parse(name):
    rows = {}
    for line in Path(name).read_text().splitlines():
        *vals, event = line.split()
        q, a, w, d, z = map(int, vals)
        assert (q,a) not in rows and d in (-1,1) and event in ("-", "PRE")
        rows[q,a] = w,d,z,event
    return rows

old = parse("reference116.raw")
previous = parse("reference-unprojected.raw")
new = parse("trial114.raw")
mid = parse("parent115.raw")
assert [len(previous),len(old),len(mid),len(new)] == [116,116,115,114]
Q = {q for q,a in new} | {v[2] for v in new.values()}
A = {a for q,a in new} | {v[0] for v in new.values()}
assert len(Q)==23 and A=={0,1,2,3,4,14,32}
assert {k:v for k,v in new.items() if v[-1]=="PRE"} == {(36,1):(0,1,25,"PRE")}
p = lambda q: 58 if q==23 else q
q = lambda q: 2 if q==59 else q
assert (2,4) not in previous and [(s,a) for (s,a),r in previous.items() if r[2]==59]==[(58,14)]
for (z,a),(w,d,r,e) in previous.items():
    assert old[q(z),a] == (w,d,q(r),e)
for (z,a),(w,d,r,e) in old.items():
    if (z,a) not in ((57,4),(58,14),(2,4)):
        assert new[p(z),a] == (w,d,p(r),e)
assert (2,4) not in new
print("Projection, literal arms, and boundary canaries verified.")

def step(rows, x, z, tape):
    a = tape.get(x,0)
    w,d,n,e = rows[z,a]
    if w: tape[x]=w
    else: tape.pop(x,None)
    return x+d,n,e,x

def paired(label,z,h,tape,limit):
    a,b=dict(tape),dict(tape)
    x=y=h
    z1=z; z2=p(z)
    i=j=0
    marks1,marks2=[],[]
    while i<limit:
        key=z1,a.get(x,0)
        assert key != (2,4)
        l1=2 if key in ((57,4),(58,14)) else 1
        l2=4 if key==(58,14) else l1
        if i+l1>limit: break
        if key==(57,4): assert a.get(x+1,0)==2
        if key==(58,14): assert a.get(x-1,0)==4
        touched=[]
        for _ in range(l1):
            x,z1,e,h1=step(old,x,z1,a); touched.append(h1)
            if e=="PRE": marks1.append(i)
            i+=1
        for _ in range(l2):
            y,z2,e,h2=step(new,y,z2,b); touched.append(h2)
            if e=="PRE": marks2.append(j)
            j+=1
        assert x==y and p(z1)==z2
        for h in touched:
            assert a.get(h,0)==b.get(h,0)
    assert len(marks1)==len(marks2) and a==b
    print(label,i,j,x,len(a),marks2)
    return i,j,marks2
assert paired("blank",42,0,{},8371599)==(8371599,8373011,[239,2077])
enc={"#":1,"X":2,"R":3}
for h,tape,lim,want in [(8,"##XRRRR#X",117246,(117246,117478,[])),(6,"##XRR#X",10000,(10000,10090,[1826]))]:
    assert paired("H4" if h==8 else "H2",12,h,{j:enc[c] for j,c in enumerate(tape)},lim)==want
