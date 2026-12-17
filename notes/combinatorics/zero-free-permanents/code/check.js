"use strict";
const assert=require("node:assert/strict");
const {compiler}=require("./compile");
function per(A) {
 const n=A.length, N=1<<n, p=Array(N).fill(0n), k=new Uint8Array(N); p[0]=1n;
 for(let s=1;s<N;s++) k[s]=k[s>>1]+(s&1);
 for(let s=0;s<N-1;s++) for(let j=0;j<n;j++) if(!(s&(1<<j))) p[s|(1<<j)]+=p[s]*BigInt(A[k[s]][j]);
 return p[N-1];
}
function verify(A) {
 const Z=compiler(A); assert(Z.every(r=>r.length===Z.length&&r.every(x=>[-2,1,2].includes(x))));
 assert.equal(per(Z),per(A)*2n**BigInt(Z.length-A.length));
}
for(const x of [-2,0,1,2]) verify([[x]]);
let replayed=0;
for(const a of [-2,0,2]) for(const b of [-2,0,2])for(const c of [-2,0,2])for(const d of [-2,0,2]){
 verify([[a,b],[c,d]]);replayed++;
}
for(const A of [[[1,0],[0,2]],[[-2,1],[1,2]],[[1,1],[0,-2]],[[1,0],[-2,1]]]){
 verify(A);replayed++;
}
const hubs=Array.from({length:10},(_,i)=>Array.from({length:10},(_,j)=>i===0||j===0?1:0));
assert.equal(compiler(hubs).length,52);
console.log({singleton:4,exactTwoByTwo:replayed,hubOrder:52});
