'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),{read,render,tape}=require('./z2-cutoff-loan94.cjs');
const K=(q,r)=>q+'/'+r;
function build(M){
 const tag=M.has('0/27')?27:7, arch=M.has('37/0');
 assert.equal(M.size,tag===27?94:95);
 for(const [q,r,w,d,n,p] of [[15,1,6,1,0,'-'],[25,6,0,1,0,'PRE'],[0,tag,1,1,25,'-'],[1,6,tag,1,0,'-']])
    assert.deepEqual(M.get(K(q,r)),[w,d,n,p]);
 const N=new Map(M);
 if(arch){
   assert.equal(tag,27);
   assert.deepEqual(M.get('42/2'),[5,-1,3,'-']); assert.deepEqual(M.get('37/0'),[7,1,28,'-']);
   N.delete('42/2');
 }else{
   assert.deepEqual(M.get('0/0'),[16,1,22,'-']);assert.deepEqual(M.get('1/16'),[3,1,12,'-']);
   assert.deepEqual(M.get('12/1'),[tag,-1,25,'-']);
   N.delete('1/16');N.delete('12/1');
 }
 for(const [q,r,w,d,n,p] of [[15,1,tag,1,0,'-'],[25,6,6,1,0,'PRE'],[0,tag,6,1,25,'-'],[0,0,3,1,37,'-'],[37,0,5,1,28,'-']])
    N.set(K(q,r),[w,d,n,p]);
 assert.equal(N.size,M.size-1);return N;
}
function common(a,b){assert.equal(a.q,b.q);assert.equal(a.h,b.h);assert.equal(a.T.size,b.T.size);for(const [h,r] of a.T)assert.equal(b.T.get(h),r);}
function vm(w,q,h){return {q,h,T:typeof w==='string'?tape(w):new Map(w),t:0};}
function pair(a){return K(a.q,a.T.get(a.h)||0);}
function step(M,a,cover){
 const k=pair(a),e=M.get(k);assert(e,'hole '+k+' at tick '+a.t);
 cover?.add(k);
 const [w,d,n]=e;if(w)a.T.set(a.h,w);else a.T.delete(a.h);
 a.h+=d;a.q=n;a.t++;
 return e;
}
function archive(M,a,coverage){
 const tag=M.has('0/27')?27:7;
 let counted=0;
 while(pair(a)!=='1/'+tag){
   if(pair(a)==='0/0')counted++;
   step(M,a,coverage);
   assert(counted<=1);
 }
 assert.equal(counted,1);
}
function test(M,N,w,q,h,limit){
 const a=vm(w,q,h),b=vm(w,q,h),coverage=new Set(),cuts=[],marks=[],joins=[];
 for(let j=0;j<15000000;j++){
   const k=pair(a);assert.equal(k,pair(b));assert.equal(a.h,b.h);
   if(k==='15/1'||k==='25/6'){
      common(a,b);
      if(k==='25/6')marks.push([a.t+1,b.t+1,a.h,a.q]);
      const old=a.t,now=b.t;
      archive(M,a);archive(N,b,coverage);
      common(a,b);joins.push([old,now,a.t,b.t,a.h,a.T.size]);continue;
   }
   if(k==='19/0'){
      common(a,b);cuts.push([a.t,b.t,a.h,a.T.size]);
      if(cuts.length===limit)return {cuts,marks,joins,coverage:[...coverage]};
   }
   assert.deepEqual(step(M,a),step(N,b,coverage));
 }
 throw Error('fuel');
}
function self(text){
 const M=read(text),N=build(M),tag=M.has('0/27')?27:7,F=[['',22,0,69],['##XRRRR#X',12,8,30],['##XRRRR#XRRRRX',2,-1,37],
  ['##XRRRR#XXRRR#XRRXX#XRRRRXXX#XXRRXXX#XRXXXRXX#XXRXXXXX',2,-1,1],['##X#XRRX#XXRRX#XRXXX#XXRXXRX#XXXRXXX',2,-1,1]];
 for(const f of F)if(f[2]<0)f[2]=f[0].length-1;
 const tests=F.map(f=>test(M,N,...f));assert.equal(new Set(tests.flatMap(x=>x.coverage)).size,N.size);
 assert.equal(tests[0].joins.length,3);
 const warm=[];
 for(const r of [0,1,2,3,4,7,24,97,511,2048]){
   const T=[[-1,6],[0,tag],[1,2],...Array.from({length:r},(_,i)=>[i+2,3])];
   const a=vm(T,25,-1),b=vm(T,25,-1);archive(M,a);archive(N,b);common(a,b);
   assert.equal(a.h,0);assert.equal(a.T.get(0),tag);assert.equal(a.T.get(r+4),5);assert.equal(a.T.get(r+5),2);
   warm.push([r,a.t,b.t,a.h,a.T.size]);
 }
 return {raw:render(N),F,tests,warm};
}
if(require.main===module){const r=self(fs.readFileSync(process.argv[2],'utf8'));if(process.argv.includes('--raw'))process.stdout.write(r.raw);else console.log(JSON.stringify({F:r.F,tests:r.tests,warm:r.warm},null,2));}
module.exports={build,test,self};
