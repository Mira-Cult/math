'use strict';
const {macro,doubled,boundary}=require('./z2-bm4-xr-cap2.cjs');
const {rawSeed,parents,expand}=require('./z2-bm4-xr.cjs');
const need=x=>{if(!x)throw Error('coverage');};
const q={moves:0,d0:0,d1:0,d2:0,d3:0,noParent:0,width1:0,m0d3:0,p0d3:0,adjacent3:0,wide3:0,
  initial:0,hidden:0,chase:0,widePeel:0,firstHigh:0,physical:0,maxBlock:0,dirty:0,chains:0};
function run(A,X,d){
  let a=macro(A,X,d),r=a.audit;
  q.moves++;q['d'+d]++;if(r.m<0)q.noParent++;if(A.length===1)q.width1++;
  if(d===3&&r.m>=0){
    if(!r.m)q.m0d3++;
    if(!r.p)q.p0d3++;
    if(r.b===1)q.adjacent3++;else q.wide3++;
  }
  for(const key of ['initial','hidden','chase','widePeel','firstHigh'])q[key]+=r[key];
  q.physical+=a.events.length;q.maxBlock=Math.max(q.maxBlock,a.events.length);
  if(X.some((c,i)=>c.some((v,j)=>j%2===0&&v!==(A[i]?.[j/2]??0))))q.dirty++;
  return a;
}
// Rectangles include trailing all-zero rows intentionally.
for(let w=1;w<=4;w++)for(let h=0;h<=3;h++){
  const b=h===2?3:2;
  for(let z=0;z<b**(w*h);z++){
    let t=z;
    const A=Array.from({length:w},()=>Array.from({length:h},()=>{let v=t%b;t=Math.floor(t/b);return v;}));
    for(let d=0;d<=3;d++)run(A,doubled(A),d);
  }
}
// Keep actual, not re-doubled, reserve rows between moves.
let rng=81732;
function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng*n/4294967296);}
for(let trial=0;trial<420;trial++){
 let h=1+rand(6),A=trial<210?rawSeed(h):Array.from({length:2+rand(5)},()=>Array.from({length:h},()=>rand(7)));
 let X=doubled(A);
 for(let k=0;k<16&&A.length;k++){
   let d=A.length>13?0:rand(4);
   ({A,X}=run(A,X,d));
 }
 q.chains++;
}
// Counterexample to deriving parent agreement from odd coordinates alone.
let D=rawSeed(4);
for(const d of [1,2,1,1,1,1,1])D=expand(D,d);
const V=D.map(c=>c.filter((_,j)=>j%2===1));
need(parents(D)[1][3]===0&&parents(V)[0][3]===2);
let rejected=false;try{boundary(V,D);}catch(e){rejected=e.message==='parent';}
need(rejected);
for(const v of Object.values(q))need(v>0);
console.log(JSON.stringify(q));
