'use strict';
const assert = require('node:assert/strict');
const raw = require('node:fs').readFileSync(process.argv[2]);
assert.equal(require('node:crypto').createHash('sha256').update(raw).digest('hex'),
  '4431b19563f6721dbf0f9039b0e29fb76a8b63ec211cac9da7b74573fd22765b');
const T = new Map(raw.toString().trim().split('\n').map(l=>{
 const [q,a,b,d,n,m]=l.split(' '); return [q+','+a,[+b,+d,+n,m]];
}));
assert.equal(T.size,93);
function run(q,h,w,t,finalQ,finalH) {
 const a=w.slice();
 for(let s=0;s<t;s++) {
   assert(q!==finalQ || h!==finalH);
   const row=T.get(q+','+(a[h]||0));
   assert(row,[q,h,a[h]].join('/')); assert.equal(row[3],'-');
   a[h]=row[0]; h+=row[1]; q=row[2];
 }
 assert.equal(q,finalQ); assert.equal(h,finalH);
 return [...a.slice(0,w.length),...(a.length>w.length?[...a.slice(w.length)]:[])].map(x=>x||0);
}
let count=0;
for(let m=1;m<=7;m++) for(let pad=0;pad<8;pad++) for(let g=0;g<8;g++) {
 const w=[6];
 for(let j=0;j<m;j++) {
  for(let i=0;i<pad+j%3;i++) w.push(2+i%2);
  w.push(2,6);
 }
 const c=w.length-1;
 for(let j=0;j<m;j++) {
  for(let i=0;i<(g+j)%5;i++) w.push(3);
  w.push(2);
 }
 w.push(...Array(g).fill(3),0);
 const E=w.length-1;
 const x=[],hs=[];
 for(let i=1;i<E;i++) {
  if(w[i]===6) hs.unshift(i);
  if(i>c&&w[i]===2) x.push(i);
 }
 x.push(E);
 const t=4+(x[0]-c-1)+2*E+hs.reduce((sum,h,i)=>sum+x[i]+x[i+1]-2*h,0);
 const expected=w.slice();
 expected[0]=27;
 for(const h of hs) expected[h]=1;
 for(const i of x.slice(0,-1)) expected[i]=5;
 assert.deepEqual(run(12,c,w,t,6,E-1),expected);
 count++;
}
console.log(count+' exact counted-stock frames');
count=0;
for(let a=0;a<128;a++) for(let b=0;b<128;b++) {
 const bitword=(j,x,y)=>Array.from({length:Math.floor(Math.log2(j+1))},(_,i)=>((j+1)>>(i))&1?x:y);
 const P=bitword(a,2,3), S=[5,...bitword(b,5,3)];
 for(let g=0;g<3;g++){
  const w=[27,...P,...(g===0?[]:[1,...Array(g).fill(2)]),1,...S,0];
  const c=w.length-2-S.length,E=w.length-1;
  const model=w.slice();
  model[0]=6; model[c]=5;
  const r=P.flatMap((v,i)=>v===3?[i+1]:[]);
  let o=0,k=0,t=1+c;
  for(let y=E-1;y>c;y--){
    if(w[y]===5) {model[y]=2;t++;}
    else {
     t+=1+2*(y-o);
     if(k<r.length){o=r[k++];model[o]=31;}
    }
  }
  assert.deepEqual(run(6,E-1,w,t,23,1),model);
  count++;
 }
}
console.log(count+' exact q6 refund frames');

let cases=0;
function donor(start, tail) {
 const w=[start,...tail,0], E=w.length-1;
 const f=tail.flatMap((v,i)=>v===1?[i+1]:[]).reverse();
 const expected=w.slice(0,-1); expected[0]=start===14?2:start;
 const k=start===14?2+f.length:1;
 expected.push(...Array(k).fill(start===3?3:2));
 let t=1+2*E;
 if(start===14) {
   t=1+E+1;
   let cur=E+2;
   for(const h of f) {t+=2*(cur-h)-1;cur++;}
   t+=cur-1;
 }
 assert.deepEqual(run(23,0,w,t,23,1),expected);
 cases++;
}
const suffixes=[[]];
for(let i=0,j=1;i<4;i++){
 const old=suffixes.slice(suffixes.length-j);
 for(const s of old) for(const a of [1,2,3,5,14,31]) suffixes.push([...s,a]);
 j*=6;
}
for(const s of suffixes){
 donor(2,s);
 if(!s.includes(31)){donor(3,s);donor(14,s);}
}
console.log(cases+' exact q23 donor kernel frames');
cases=0;
let source=71;
for(let j=0;j<1024;j++){
 let next=(n)=>{source=(Math.imul(source,1664525)+1013904223)>>>0;return (source>>>10)%n;};
 const stem=Array.from({length:next(20)},()=>1+next(3));
 const w=[5,...stem,0], expected=[6,...stem.map(a=>a===1?6:a),0];
 assert.deepEqual(run(23,0,w,stem.length+1,19,w.length-1),expected);
 cases++;
}
console.log(cases+' exact final graph-cut owner frames');

for(const r of [...Array.from({length:129},(_,i)=>i),2048,8192]) {
 const w=[6,27,2,...Array(r).fill(3)], a=w.slice(), events=[];
 let q=25,h=0;
 for(let s=0;s<4*r+15;s++) {
  assert(q!==1||h!==1||a[1]!==27);
  const row=T.get(q+','+(a[h]||0)); assert(row);
  if(row[3]==='PRE')events.push([s,q,h,a[h],0]);
  a[h]=row[0];h+=row[1];q=row[2];
 }
 assert.equal(q,1);assert.equal(h,1);
 assert.deepEqual(a,[6,27,2,...Array(r+2).fill(3),5,2]);
 assert.deepEqual(events,[[0,25,0,6,0]]);
}
console.log('131 exact warm mark frames');
