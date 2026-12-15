'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),path=require('node:path');
const sha=x=>require('node:crypto').createHash('sha256').update(x).digest('hex');
const raw=fs.readFileSync(process.argv[2]),oracle=path.resolve(process.argv[3]);
assert.equal(sha(raw),'4431b19563f6721dbf0f9039b0e29fb76a8b63ec211cac9da7b74573fd22765b');
assert.equal(sha(fs.readFileSync(oracle)),'de6ebb3c9f7484d4b8eef177251b8e3dbde5137d696f2ba68dbb43bc359b24b6');
const B=require(oracle);
const zero=h=>Array(h).fill(0),one=h=>Array(h).fill(1);
const start=h=>[zero(h),one(h),[2,...zero(h-1)]], near=h=>B.encode(start(h));
for(let h=1;h<=64;h++){
 assert.equal(near(h),'##X'+'R'.repeat(h)+'#XRX');
 assert.equal(B.encode(B.expand(start(h),1)),'##X'+'R'.repeat(h)+'#XX'+'R'.repeat(h));
}
assert.equal(B.encode(B.expand([[0,0],[1,1],[2,2]],1)),'##XRR#XRXR');
const T=new Map(raw.toString().trim().split('\n').map(l=>{
 const [q,a,b,d,n,m]=l.split(' ');return [q+','+a,[+b,+d,+n,m]];
}));
let tape=new Map(),q=22,h=0,H=1,prior=null,cuts=0,pops=0,marks=[];
for(let t=0;cuts<69;t++){
 assert(t<6000000);
 const a=tape.get(h)||0;
 if(q===19&&a===0){
   const bare=Array.from({length:h+1},(_,i)=>{
     const x={6:'#',2:'X',3:'R'}[tape.get(i-1)];assert(x);return x;
   }).join('');
   const s=B.pack(B.terms(bare).map((w,i)=>w+'X'.repeat(i-w.split('X').length+1)));
   let z=prior??near(H);
   while(!B.terms(z).at(-1).includes('R')){z=B.rewrite(z,1).out;pops++;}
   assert(B.terms(z).length>2);
   assert.equal(s,B.rewrite(z,1).out);
   if(cuts===0)assert.equal(t,35);
   prior=s;cuts++;
 }
 const row=T.get(q+','+a); assert(row);
 const [b,d,n,m]=row;
 if(m==='PRE'){
   assert.equal(q,25);assert.equal(a,6);assert.equal(h,-1);
   assert.equal(tape.size,H+2); // [6,27,X,R^(H-1)]
   assert.equal(tape.get(0),27);assert.equal(tape.get(1),2);
   for(let i=2;i<=H;i++)assert.equal(tape.get(i),3);
   let z=prior;
   while(B.terms(z).length>2){
      assert(!B.terms(z).at(-1).includes('R'));
      z=B.rewrite(z,1).out;pops++;
   }
   assert.equal(z,B.seed(H));prior=null;H++;marks.push(t+1);
 }
 if(b)tape.set(h,b);else tape.delete(h);
 h+=d;q=n;
}
assert.deepEqual({cuts,marks,pops},{cuts:69,marks:[172,1634],pops:8});
console.log({cuts,marks,pops});
