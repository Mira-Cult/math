'use strict';
// node run-z2-bm4-xr.cjs
const {seed,terms,valid,rewrite,rawSeed,parents,expand,encode}=require('./z2-bm4-xr.cjs');
const need=(x,why)=>{ if(!x)throw Error(why??'check'); };
const s={cases:0,empty:0,pop:0,copy:0,m0:0,p0:0,unit:0,wide:0,trim0:0,trimX:0,shortP:0,
  keptR:0,clippedRaw:0,passC3:0,passC4:0,maxOutColumns:0,blankStages:0};
function check(A,d){
  const word=encode(A), out=rewrite(word,d), B=expand(A,d);
  need(valid(out.out)&&encode(B)===out.out,JSON.stringify({A,d,word,out}));
  s.cases++;s[out.op]++;
  if(d===3) s.passC3++;
  if(d===4) s.passC4++;
  s.maxOutColumns=Math.max(s.maxOutColumns,B.length);
  if(A.length&&B.length&&B[0].length<A[0].length)s.clippedRaw++;
  if(out.op==='copy'){
    const {m,p,b,L,trim,prepared}=out,C=terms(word);
    need(b>0&&p+b===L&&B.length===L+d*b&&valid(prepared));
    need(prepared===encode(B.slice(0,L+1)),'prepared endpoint');
    if(!m)s.m0++;
    if(!p)s.p0++;
    s[b===1?'unit':'wide']++;
    s[trim===0?'trim0':'trimX']++;
    const n=(C[p].match(/R/g)??[]).length;
    if(n<m)s.shortP++;
    if(n>m)s.keptR++;
  }
  return B;
}
for(const d of [3,4]){
  for(let width=0;width<=4;width++)for(let height=0;height<=3;height++){
    const base=height<=2?3:2;
    for(let bits=0;bits<base**(width*height);bits++){
      let k=bits;
      const A=Array.from({length:width},()=>Array.from({length:height},()=>{let x=k%base;k=Math.floor(k/base);return x;}));
      check(A,d);
    }
  }
  let state=82736;
  function rand(n){state=(Math.imul(1664525,state)+1013904223)>>>0;return Math.floor(n*state/4294967296);}
  for(let j=0;j<2000;j++){
    const w=2+rand(9),h=1+rand(7),A=Array.from({length:w},()=>Array.from({length:h},()=>rand(5)));
    check(A,d);
  }
  // Crossing row 1: 0→2 and 1→3. A word of balanced brackets alone would not suffice.
  const cross=[[0,0],[1,2],[2,1],[2,3]];
  need(parents(cross)[1].join()==='-1,0,0,1');
  check(cross,d);
  for(let h=0;h<=8;h++){
    let A=rawSeed(h);need(encode(A)===seed(h));
    for(let t=0;t<7&&A.length;t++)A=check(A,d);
    if(h<=1){need(!A.length,'stage completion');s.blankStages++;}
  }
}
for(const d of [0,1,2,5])for(const A of [[],[[]],[[0],[0]],rawSeed(8),[[0,0],[1,2],[2,1],[2,3]]])check(A,d);
const a=seed(3), b='##XRR#XRRX#XRRXX', c='##XRR#XRRX#XRXRX#XRXXRX#XRXXXRX';
need(rewrite(a,3).out===b&&rewrite(b,3).out===c,'fixture');
need(rewrite(a,3,'early-insert').out!==b,'placement control');
need(rewrite(a,3,'extra-clone').out!==b,'length control');
need(rewrite(b,3,'off-by-one').out!==c,'row-skip control');
for(const key of Object.keys(s))need(s[key]>0,key);
console.log(JSON.stringify(s));
