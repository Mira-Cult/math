'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const raw=fs.readFileSync(process.argv[2]);
assert.equal(require('node:crypto').createHash('sha256').update(raw).digest('hex'),
 '4431b19563f6721dbf0f9039b0e29fb76a8b63ec211cac9da7b74573fd22765b');
const T=new Map(raw.toString().trim().split('\n').map(l=>{
 const [q,a,b,d,n,p]=l.split(' '); return [q+','+a,[+b,+d,+n,p]];
}));
function run(q,h,a,stop,steps) {
 a=a.slice();
 for(let t=0;t<steps;t++){
  assert(!stop(q,h,a),'early exit');
  const r=T.get(q+','+(a[h]||0)); assert(r,[q,h,a[h]].join('/'));
  assert.equal(r[3],'-'); a[h]=r[0]; h+=r[1];q=r[2];
 }
 assert(stop(q,h,a),'missing exit');
 while(a.length&&a.at(-1)===0)a.pop();
 return a;
}
function waveExpected(rows,tail) {
 const out=[];
 for(const [i,u] of rows.entries()) {
  out.push(i===0?6:1,i===0?2:3);
  let armed=u[0]===2;
  for(const a of u.slice(1)){
   if(a===3)out.push(3);
   else if(a===2){out.push(armed?14:2);armed=false;}
   else {if(armed)return null;out.push(2);armed=true;}
  }
 }
 return [...out,5,...tail,1,2];
}
const cells=[[]];
for(let i=0;i<3;i++)for(const v of cells.slice().filter(w=>w.length===i))
 for(const a of [2,3,14]) cells.push([...v,a]);
let total=0;
for(const a of [2,3])for(const b of [2,3])for(const v of cells)for(const w of cells){
 const rows=[[a,...v],[b,...w]],tail=[2,1,2,3];
 const exp=waveExpected(rows,tail);
 if(!exp)continue;
 const input=[1,...rows[0],1,...rows[1],5,...tail];
 const E=input.length, actual=run(23,0,input,(q,h)=>q===23&&h===2,2*E+4);
 assert.deepEqual(actual,exp);total++;
}
console.log(total+' exact legal header waves');
total=0;
for(let m=0;m<8;m++)for(let n=0;n<8;n++)for(let k=0;k<8;k++){
 const p=[6,...Array(m).fill(2),...Array(n).fill(3),3,...Array(k).fill(6),2];
 assert.deepEqual(run(19,p.length,p,(q,h)=>q===12&&h===0,p.length),p.slice(0,m+n+1));
 total++;
}
console.log(total+' exact cleanup waves');
