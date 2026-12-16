"""An exact third optimal layout; check native quadratic-field geometry and unique owners."""
from endpoint_rack_gap import Q,q,F,dot,sub,combinations,load,eight,marks,chartrows
from pathlib import Path
import sys,json
def check():
 if sys.flags.optimize:raise RuntimeError('assertions required')
 d=Path(__file__).resolve().parent;o=json.loads((d/'stabs18-endpoint-window.json').read_text());p=json.loads((d/'seven-tilt18.json').read_text());HH=Q(*map(F,p['side']));assert HH==Q(F(7,2),F(1,2))
 u=Q(F(1,4),F(1,4)),Q(F(-1,4),F(1,4));assert dot(u,u)==q(1);B=[((q(1),q(0)),(q(0),q(1))),(u,(-u[1],u[0]))];R=marks(o);P={j:(t,(Q(*map(F,x)),Q(*map(F,y))))for j,t,x,y in p['centers']};assert len(P)==len(p['centers'])==18 and all(t in (0,1)for t,z in P.values())and sum(t for t,z in P.values())==7
 def rad(i,a):return F(1,2)*sum((abs(dot(v,a))for v in B[P[i][0]]),q(0))
 for i,(t,z)in P.items():
  assert all(rad(i,a)<=dot(a,z)<=HH-rad(i,a)for a in B[0]);ds=[max(abs(dot(a,sub(z,r)))for a in B[t])for r in R];assert ds.count(min(ds))==1 and ds.index(min(ds))==i and min(ds)<q(F(1,2))
 for i,j in combinations(P,2):
  assert any(abs(dot(a,sub(P[i][1],P[j][1])))>=rad(i,a)+rad(j,a)for a in B[P[i][0]]+B[P[j][0]])
 assert sum(1<<j for j in P)==2096079==chartrows(o,18)[137]
 for f in (load,eight):
  H,Z,a=f();assert H==HH and sum(t for t,z in Z.values())in (6,8)
 print('PASS third exact optimum: 7 tilted, 11 axial, 72 walls and 153 genuine pair separations, 18 unique nearest marks in full orbit 137.')
if __name__=='__main__':check()
