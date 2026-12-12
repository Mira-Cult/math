'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const key=(q,g)=>q+'/'+g;
function read(raw){const M=new Map();for(const l of raw.trim().split('\n')){
 const m=l.match(/^(\d+) (\d+) (\d+) (-?1) (\d+) (-|PRE)$/);if(!m)throw Error('raw '+l);
 const [,q,r,w,d,n,pre]=m;M.set(key(+q,+r),[+w,+d,+n,pre]);
 }return M;}
function build(M){
 assert.equal(M.size,96);
 for(const [q,g,w,d,n,p] of [[12,1,6,-1,36,'-'],[12,6,6,-1,36,'-'],[36,2,2,1,15,'-'],[36,3,3,1,15,'-'],[36,6,0,1,0,'PRE'],[0,6,1,1,25,'-'],[15,6,6,1,15,'-']])assert.deepEqual(M.get(key(q,g)),[w,d,n,p]);
 const N=new Map(M);
 for(const [q,g] of [[36,2],[36,3],[36,6],[15,6],[0,6]])N.delete(key(q,g));
 for(const [q,g,w,d,n,p] of [[12,1,27,-1,25,'-'],[12,6,27,-1,25,'-'],[25,6,0,1,0,'PRE'],[25,27,6,1,15,'-'],[0,27,1,1,25,'-']])N.set(key(q,g),[w,d,n,p]);
 assert.equal(N.size,94);return N;
}
function render(m){
 return [...m.entries()].map(([k,a])=>{const [q,g]=k.split('/').map(Number);return [q,g,...a];}).sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(a=>a.join(' ')).join('\n')+'\n';
}
const tape=w=>new Map([...w].map((c,i)=>[i,({ '#':6, X:2, R:3 })[c]]));
function vm(w,q,h){return {q,h,m:tape(w)};}
const pair=(v)=>[v.q,v.m.get(v.h)||0];
function step(S,a){const [w,d,n]=a;if(w)S.m.set(S.h,w);else S.m.delete(S.h);S.h+=d;S.q=n;}
const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
function run(old,fresh,w,q,h,limit){
 const u=vm(w,q,h),v=vm(w,q,h),hits=new Set(),physical=[],cuts=[],marks=[];
 let stage='clear',loan=null,issued=0,closed=0,warmed=0;
 for(let i=0;i<15000000;i++){
   const ug=u.m.get(u.h)||0,vg=v.m.get(v.h)||0;
   const k=key(u.q,ug),l=key(v.q,vg),a=old.get(k),b=fresh.get(l);
   if(!a||!b||u.h!==v.h)throw Error('hole or head '+[i,k,l,u.h,v.h]);
   hits.add(l);
   if(a[3]==='PRE' || b[3]==='PRE'){
     assert.equal(a[3],b[3]);assert.equal(stage,'predecessor');
     assert.equal(loan,u.h+1);assert.equal(u.m.get(loan),6);assert.equal(v.m.get(loan),27);
     marks.push([i+1,u.h,v.q,vg]);
   }
   if(k==='19/0'){assert.equal(stage,'clear');assert.equal(u.m.size,v.m.size);for(const [x,g] of u.m)assert.equal(v.m.get(x),g);
     cuts.push([i,u.h,u.m.size]);if(cuts.length===limit)return {cuts,marks,issued,closed,warmed,hits:[...hits]};}
   if(stage==='clear'){
     assert.equal(u.q,v.q);assert.equal(ug,vg);
     if(k==='12/1'||k==='12/6'){
       assert.deepEqual(a,[6,-1,36,'-']);assert.deepEqual(b,[27,-1,25,'-']);
       loan=u.h;stage='predecessor';issued++;
     }else assert.deepEqual(a,b);
   }else if(stage==='predecessor'){
     assert.equal(u.h,loan-1);assert.equal(u.q,36);assert.equal(v.q,25);assert.equal(ug,vg);
     if(ug===6){assert.deepEqual(a,b);stage='warm';}
     else {assert(ug===2||ug===3);assert.deepEqual(a,[ug,1,15,'-']);assert.deepEqual(b,[ug,1,25,'-']);stage='ordinary';}
   }else{
     assert.equal(u.h,loan);assert.equal(ug,6);assert.equal(vg,27);
     if(stage==='warm'){
       assert.equal(u.q,0);assert.equal(v.q,0);assert.deepEqual(a,b);warmed++;
     }else{
       assert.equal(u.q,15);assert.equal(v.q,25);assert.deepEqual(a,[6,1,15,'-']);assert.deepEqual(b,a);
     }
     stage='clear';loan=null;closed++;
   }
   step(u,a);step(v,b);
 }
 throw Error('fuel');
}
function self(raw){
 const old=read(raw),newM=build(old);
 const f=[['',22,0,69],['##XRRRR#X',12,8,30],
 ['##XRRRR#XRRRRX',2,12,37],
 ['##XRRRR#XXRRR#XRRXX#XRRRRXXX#XXRRXXX#XRXXXRXX#XXRXXXXX',2,49,1],
 ['##X#XRRX#XXRRX#XRXXX#XXRXXRX#XXXRXXX',2,34,1]];
 for(let i=2;i<f.length;i++)f[i][2]=f[i][0].length-1;
 const r=f.map(x=>run(old,newM,...x));assert.equal(new Set(r.flatMap(x=>x.hits)).size,94);
 assert.deepEqual(r.map(x=>x.cuts[x.cuts.length-1][0]),[5279929,108955,328721,739,1152]);
 assert.deepEqual(r[0].marks,[[192,-1,25,6],[1678,-1,25,6]]);
 return {raw:render(newM),fixtures:f,r};
}
if(require.main===module){
 const out=self(fs.readFileSync(process.argv[2],'utf8'));
 if(process.argv.includes('--raw'))process.stdout.write(out.raw);else console.log(JSON.stringify({fixtures:out.fixtures,r:out.r},null,2));
}
module.exports={read,build,render,run,self,tape};
