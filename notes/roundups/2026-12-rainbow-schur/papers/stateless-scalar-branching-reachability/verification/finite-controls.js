'use strict';
const assert=require('node:assert/strict');
const mod=(a,g)=>((a%g)+g)%g;
const sorted=S=>[...S].sort((a,b)=>a-b);
function sums(A,B) {
  const C=new Set();
  for(const a of A) for(const b of B) C.add(a+b);
  return C;
}
function literal(seeds,rules,cap) {
  const R=new Set(seeds.filter(x=>x<=cap));
  let changed=true;
  while(changed) {
    changed=false;
    for(const [k,c] of rules) {
      let S=new Set([0]);
      for(let i=0;i<k;i++) S=sums(S,R);
      for(const a of S) {
        const z=a+c;
        if(z>=0&&z<=cap&&!R.has(z)) {R.add(z);changed=true;}
      }
    }
  }
  return R;
}
function residueModel(seeds,rules) {
  const B=Math.max(...seeds), r=Math.max(1,...rules.map(x=>x[0]));
  const C=Math.max(0,...rules.map(x=>Math.abs(x[1]))), L=Math.max(1,r*B+C);
  const shifts=rules.map(([k,c])=>(k-1)*B+c), g=shifts.find(x=>x>0);
  if(g===undefined) return {bound:B, member:x=>x<=B&&literal(seeds,rules,B).has(x)};
  const j=rules.findIndex(([k])=>k>=2), generators=[...shifts];
  if(j>=0) for(const b of seeds) generators.push(shifts[j]+b-B);
  const a=Array(g).fill(Infinity), queue=[];
  for(const s of j>=0?[B]:seeds) {
    const v=s+g*L,i=mod(v,g);
    if(!Number.isFinite(a[i])) {a[i]=v;queue.push(i);}
  }
  for(let m=0;m<queue.length;m++) {
    const x=a[queue[m]];
    for(const t of generators) {
      const v=x+t,i=mod(v,g);
      if(!Number.isFinite(a[i])) {a[i]=v;queue.push(i);}
    }
  }
  for(const s of seeds) a[mod(s,g)]=Math.min(s,a[mod(s,g)]);
  let changed=true;
  while(changed) {
    changed=false;
    for(const [k,c] of rules) {
      let b=Array(g).fill(Infinity);b[0]=0;
      for(let j=0;j<k;j++) {
        const z=Array(g).fill(Infinity);
        for(let i=0;i<g;i++) for(let l=0;l<g;l++)
          z[(i+l)%g]=Math.min(z[(i+l)%g],b[i]+a[l]);
        b=z;
      }
      for(const x of b) if(Number.isFinite(x)) {
        const z=x+c,i=mod(z,g),v=z<0?i:z;
        assert(Number.isFinite(a[i]));
        if(v<a[i]) {a[i]=v;changed=true;}
      }
    }
  }
  const M=B+2*g*L;
  return {bound:M+C+g, member:x=>x>=a[mod(x,g)]};
}
function literalByNodes(seeds,rules,K) {
  const R=[new Set(seeds)];
  for(let n=1;n<=K;n++) {
    const V=new Set();
    for(const [k,c] of rules) {
      function append(i,budget,sum) {
        if(i===k) {if(budget===0&&sum+c>=0) V.add(sum+c);return;}
        for(let j=0;j<=budget;j++) for(const z of R[j]) append(i+1,budget-j,sum+z);
      }
      append(0,n-1,0);
    }
    R.push(V);
  }
  return R;
}
function inventoryByNodes(seeds,rules,K) {
  const R=Array.from({length:K+1},()=>new Set());
  function get(m,slots,offset) {
    let leaves=new Set([0]);
    for(let i=0;i<slots;i++) leaves=sums(leaves,seeds);
    for(const b of leaves) if(b+offset>=0) R[m].add(b+offset);
    if(m===K) return;
    for(const [k,c] of rules) get(m+1,slots+k-1,offset+c);
  }
  get(0,1,0);
  return R;
}
let rng=20261214;
const rand=m=>((rng=Math.imul(rng,1664525)+1013904223>>>0)%m);
let comparisons=0, countChecks=0;
for(let sample=0;sample<160;sample++) {
  const seeds=[0,1,2,3].filter(()=>rand(7)<3);
  if(!seeds.length) seeds.push(rand(4));
  const rules=Array.from({length:2+rand(4)},()=>[1+rand(3),rand(7)-3]);
  const fit=residueModel(seeds,rules), cap=Math.max(32,fit.bound);
  const all=literal(seeds,rules,cap);
  for(let t=0;t<=cap;t++) {assert.equal(fit.member(t),all.has(t)); comparisons++;}
  if(sample<48) {
    const a=literalByNodes(seeds,rules,4), b=inventoryByNodes(seeds,rules,4);
    for(let j=0;j<a.length;j++) {assert.deepEqual(sorted(a[j]),sorted(b[j]));countChecks++;}
  }
}
// Exact capped-rank construction in the two-dimensional conserving family.
let rankChecks=0;
for(let h=1;h<=6;h++) {
  const D=3**h,N=10*D,c=[];
  for(let i=1;i<=h;i++){
    const t=7*3**(h-i);
    c.push(i%2?N-t:t-2*N);
  }
  let S=new Set([D]);const goal=h%2?N-1:1;
  for(let s=0;s<=h;s++){
    assert.equal(S.has(goal),s===h, 'sharp rank in the conserved two-coordinate family');
    assert([...S].every(x=>Math.min(x,N-x)%2===1));
    rankChecks++;
    if(s===h) break;
    const next=new Set(S), work=[...S];
    for(let j=0;j<work.length;j++) for(const y of S) for(const off of c){
      const z=work[j]+y+off;
      if(z>=0&&z<=N&&!next.has(z)) {next.add(z);work.push(z);}
    }
    S=next;
  }
}
// Literal finite saturation of the fixed-control copy/compare presentation.
let controlChecks=0;
const delta=(xs,ys)=>xs.map((x,i)=>x+ys[i]);
for(let M=1;M<=9;M++){
  const rules=[];
  const add=(from,to,c)=>rules.push({from,to,c});
  add(['ready'],'ml',[0,0,0,0,0,0]); add(['ready'],'mr',[0,0,0,0,0,0]);
  add(['ml'],'ml',[-1,0,1,0,1,0]); add(['ml'],'ml',[0,-1,0,1,1,0]);
  add(['ml'],'left',[0,0,0,0,-M,0]);
  add(['mr'],'mr',[-1,0,1,0,1,0]); add(['mr'],'mr',[0,-1,1,0,0,1]);
  add(['mr'],'right',[0,0,-M,0,0,0]);
  add(['left','right'],'cmp',[0,M,0,0,0,0]);
  add(['cmp'],'cmp',[1,-1,-1,1,-1,1]);
  add(['cmp'],'ready',[1,-1,0,-M,0,-M]);
  const G=new Map();
  const update=(s,v,h)=>{
    if(v.some(x=>x<0)) return false;
    assert(v.every(x=>x<=M));
    if(!G.has(s)) G.set(s,new Map());
    const S=G.get(s),k=v.join(',');
    if(S.has(k)&&S.get(k).h<=h) return false;
    S.set(k,{v,h});return true;
  };
  update('ready',[0,M,0,0,0,0],0);
  for(let change=true;change;) {
    change=false;
    for(const {from,to,c} of rules) {
      const A=[...(G.get(from[0])??new Map()).values()];
      if(from.length===1){
        for(const a of A) change=update(to,delta(a.v,c),a.h)||change;
      } else {
        const B=[...(G.get(from[1])??new Map()).values()];
        for(const a of A) for(const b of B)
          change=update(to,delta(delta(a.v,b.v),c),a.h===b.h?a.h+1:Math.max(a.h,b.h))||change;
      }
    }
  }
  const R=G.get('ready');
  assert.equal(R.size,M+1);
  for(let v=0;v<=M;v++){
    assert.equal(R.get([v,M-v,0,0,0,0].join(',')).h,v);
    controlChecks++;
  }
}
console.log('0291 finite controls:',comparisons,'scalar cutoff values;',countChecks,'exact node inventories;',rankChecks,'conserved rank thresholds;',controlChecks,'copy/compare rank targets');
