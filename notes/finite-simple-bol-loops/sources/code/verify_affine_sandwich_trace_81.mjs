// Scope: the 81-point finite control, not the general trace theorem.
const ok = b => { if (!b) throw Error("finite check failed"); };
const triples = Array.from({length:27}, (_,i) => [Math.floor(i/9),Math.floor(i/3)%3,i%3]);
const mod = x => (x%3+3)%3;
const enc = a => 9*mod(a[0])+3*mod(a[1])+mod(a[2]);
const pts = Array.from({length:81}, (_,i)=>i);
const g = (x,y) => {
  const a=triples[x%27], b=triples[y%27], j=Math.floor(x/27);
  return 27*((j+Math.floor(y/27))%3)+enc(a.map((t,i)=>t+b[mod(i-j)]));
};
const key = p => p.join(",");
const closure = (id, gen) => {
  const ans=[id], seen=new Set([key(id)]);
  for(const h of ans) for(const f of gen) {
    const p=h.map(i=>f[i]), k=key(p);
    if(!seen.has(k)) {seen.add(k); ans.push(p);}
  }
  return ans;
};
const subgroup = Array.from({length:9}, (_,i)=>13*Math.floor(i/3)+27*(i%3));
const coords = new Map(subgroup.map((v,i)=>[v,i]));
const sandwiches=closure(pts,pts.map(x=>pts.map(y=>g(x,g(y,x)))));
const restrictions=new Map;
for(const f of sandwiches) {
  const p=subgroup.map(x=>coords.get(f[x]));
  if(p.every(x=>x!==undefined)) restrictions.set(key(p),p);
}
const linear=[...restrictions.values()].filter(p=>p[0]===0);
const nine=Array.from({length:9},(_,i)=>i);
const swap=nine.map(i=>3*Math.floor(i/3)+(i%3+Math.floor(i/3))%3);
const inv=nine.map(i=>swap.indexOf(i));
const joint=closure(nine,[...linear,...linear.map(p=>nine.map(i=>swap[p[inv[i]]]))]);
ok(sandwiches.length===243 && restrictions.size===27 && linear.length===3);
ok(key(nine.filter(i=>linear.every(f=>f[i]===i)))==="0,3,6");
ok(joint.length===24);
console.log("81 points; 243 sandwich permutations; 27 restrictions; 3 fixing the origin; forbidden joint linear group of order 24.");
