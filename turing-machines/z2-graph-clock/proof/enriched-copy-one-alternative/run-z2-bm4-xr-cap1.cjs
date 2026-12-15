'use strict';
const {macro,lift,anchors,boundary,boot}=require('./z2-bm4-xr-cap1.cjs');
const {rawSeed,parents,expand}=require('./z2-bm4-xr.cjs');
const need=(x,s='coverage')=>{if(!x)throw Error(s);};
const q={moves:0,d0:0,d1:0,d2:0,noParent:0,width1:0,m0d2:0,p0d2:0,adjacent2:0,wide2:0,
  high:0,chase:0,wide:0,physical:0,maxBlock:0,hidden:0,chains:0,maxWidth:0};
function run(A,X,a,H,d){
  let z=macro(A,X,a,H,d),r=z.audit;
  q.moves++;q['d'+d]++;if(r.m<0)q.noParent++;if(A.length===1)q.width1++;
  if(d===2&&r.m>=0){
    if(!r.m)q.m0d2++;
    if(!r.p)q.p0d2++;
    if(A.length-1-r.p===1)q.adjacent2++;else q.wide2++;
  }
  for(const key of ['high','chase','wide'])q[key]+=r[key];
  q.physical+=z.events.length;q.maxBlock=Math.max(q.maxBlock,z.events.length);
  q.maxWidth=Math.max(q.maxWidth,X.length,z.X.length);
  if(X.length>2*A.length)q.hidden++;
  return z;
}
for(let w=1;w<=4;w++)for(let h=0;h<=3;h++){
  const b=h===2?3:2;
  for(let z=0;z<b**(w*h);z++){
    let t=z;
    const A=Array.from({length:w},()=>Array.from({length:h},()=>{let v=t%b;t=Math.floor(t/b);return v;}));
    for(let d=0;d<=2;d++)run(A,lift(A),anchors(A),h,d);
  }
}
let rng=81732;
function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng*n/4294967296);}
for(let trial=0;trial<300;trial++){
 let H=1+rand(5),A=trial<150?rawSeed(H):Array.from({length:2+rand(5)},()=>Array.from({length:H},()=>rand(7)));
 let X=lift(A),a=anchors(A);
 for(let k=0;k<14&&A.length;k++){
   let d=A.length>10?0:rand(3);
   ({A,X,a}=run(A,X,a,H,d));
 }
 q.chains++;
}

for(let h=0;h<=12;h++){
 let B=boot(h);
 for(let d of [0,1,2])run(B.A,B.X,B.a,h,d);
}
for(let H=0;H<=4;H++)for(let trial=0;trial<12;trial++){
 let {A,X,a}=boot(H);
 for(let j=0;j<10&&A.length;j++)({A,X,a}=run(A,X,a,H,A.length>8?0:rand(3)));
 q.chains++;
}
// No direct use of the conventional seed as the cap-1 machine!
for(let h=0;h<=20;h++){
 let A=rawSeed(h),n=0;
 while(A.length){A=expand(A,1); ++n; need(n<=h+2);}
 need(n===h+2);
}

for(const v of Object.values(q))need(v>0);
console.log(JSON.stringify(q));