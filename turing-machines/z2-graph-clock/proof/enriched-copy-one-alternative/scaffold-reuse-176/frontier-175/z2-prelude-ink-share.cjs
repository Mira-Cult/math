'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const {read,render,tape}=require('./z2-cutoff-loan94.cjs');
const K=(q,r)=>q+'/'+r, map=g=>g===16?31:g;
function used(M){return [...new Set([...M.entries()].flatMap(([k,[w]])=>[+k.split('/')[1],w]))].sort((a,b)=>a-b);}
function build(M){
 assert([93,94].includes(M.size));
 assert.deepEqual(M.get('15/0'),[16,-1,1,'-']);assert.deepEqual(M.get('15/16'),[0,-1,6,'-']);
 assert(!M.has('15/31'));
 assert.deepEqual([...M].filter(([k,[w]])=>k.endsWith('/16')||w===16).map(e=>e[0]).sort(),['15/0','15/16']);
 const T=new Map();for(const [k,[w,d,n,p]] of M){
   const [q,g]=k.split('/').map(Number),kk=K(q,map(g)),a=[map(w),d,n,p];
   if(T.has(kk))assert.deepEqual(T.get(kk),a);else T.set(kk,a);
 }
 assert.equal(T.size,M.size);assert.equal(used(T).length,used(M).length-1);
 return T;
}
const fixture=[
 ['',22,0,69],['##XRRRR#X',12,8,30],['##XRRRR#XRRRRX',2,-1,37],
 ['##XRRRR#XXRRR#XRRXX#XRRRRXXX#XXRRXXX#XRXXXRXX#XXRXXXXX',2,-1,1],
 ['##X#XRRX#XXRRX#XRXXX#XXRXXRX#XXXRXXX',2,-1,1],
];
for(const f of fixture)if(f[2]<0)f[2]=f[0].length-1;
function replay(A,B,w,q,h,limit){
 const x=tape(w),y=tape(w),cuts=[],marks=[],seen=new Set();
 const count={install:0,redeem:0,paint31:0};
 let live16=null,real31=new Set(),peak31=0;
 for(let i=0;i<15000000;i++){
   const a=x.get(h)||0,b=y.get(h)||0;
   assert.equal(b,map(a));const old=A.get(K(q,a)),fresh=B.get(K(q,b));
   if(!old||!fresh)throw Error('hole at '+i+' / '+q+'/'+a);
   const [ww,d,n,e]=old;assert.deepEqual(fresh,[map(ww),d,n,e]);seen.add(K(q,b));
   if(e==='PRE'||q===19&&a===0){
     for(const [j,z] of x)assert.equal(y.get(j),map(z));assert.equal(x.size,y.size);
     assert.equal(live16,null);assert.equal(real31.size,0);
     if(e==='PRE')marks.push([i+1,h,q,a]);else{cuts.push([i,h,x.size]);if(cuts.length===limit)return {cuts,marks,seen:[...seen],...count,peak31};}
   }
   if(ww===16){assert.equal(K(q,a),'15/0');assert.equal(live16,null);assert.equal(real31.size,0);live16=h;count.install++;}
   if(a===16){assert.equal(K(q,a),'15/16');assert.equal(live16,h);assert.equal(real31.size,0);live16=null;count.redeem++;}
   if(K(q,b)==='15/31')assert.equal(a,16);
   if(ww===31&&a!==31){assert.equal(K(q,a),'8/3');assert.equal(live16,null);real31.add(h);count.paint31++;peak31=Math.max(peak31,real31.size);}
   if(a===31&&ww!==31){assert.equal(K(q,a),'23/31');assert(real31.delete(h));}
   if(ww){x.set(h,ww);y.set(h,map(ww));}else{x.delete(h);y.delete(h);}
   h+=d;q=n;
 }
 throw Error('fuel');
}
function congruence(M){
 const G=used(M),rows=[...M.entries()].map(([k,v])=>[...k.split('/').map(Number),...v]);
 const tests=[],wins=[];
 for(let i=1;i<G.length;i++)for(let j=i+1;j<G.length;j++){
    const u=new Map(G.map(g=>[g,g]));const root=x=>u.get(x)===x?x:root(u.get(x));
    function join(x,y){const a=root(x),b=root(y);if(a===b)return false;u.set(Math.max(a,b),Math.min(a,b));return true;}
    join(G[i],G[j]);let reject=null;
    for(;;){
     const m=new Map();let more=false;
     for(const r of rows){
       const [q,g,w,d,n,p]=r,code=K(q,root(g)),prior=m.get(code);
       if(prior){
         if(prior[3]!==d||prior[4]!==n||prior[5]!==p){reject=[prior,r];break;}
         more=join(prior[2],w)||more;
       }else m.set(code,r);
     }
     if(reject||!more)break;
    }
    if(reject)tests.push([G[i],G[j],reject]);else wins.push([G[i],G[j],[...u].map(([x])=>[x,root(x)])]);
 }
 return {n:tests.length+wins.length,tests,wins};
}
function self(raw){
 const p=read(raw),q=build(p),r=fixture.map(f=>replay(p,q,...f));
 assert.equal(new Set(r.flatMap(o=>o.seen)).size,q.size);
 assert.deepEqual(r[0].marks,[[172,-1,25,6],[1634,-1,25,6]]);
 const further=congruence(q);assert.equal(further.wins.length,0);
 return {raw:render(q),fixture,r,inks:used(q),further};
}
if(require.main===module){const z=self(fs.readFileSync(process.argv[2],'utf8'));if(process.argv.includes('--raw'))process.stdout.write(z.raw);else console.log(JSON.stringify(z,null,2));}
module.exports={build,replay,congruence,self,fixture};
