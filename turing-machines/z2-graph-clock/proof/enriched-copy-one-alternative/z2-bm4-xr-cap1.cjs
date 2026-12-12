'use strict';
// Generated operations use only physical indices 0 and 1.
const {rawSeed,parents,expand}=require('./z2-bm4-xr.cjs');
const need=(x,s='check')=>{if(!x)throw Error(s);};
const height=A=>A[0]?.length??0;
const P=(Q,i,r)=>Q[r]?.[i]??-1;
const D=(Q,i,r)=>{let out=[];for(let j=P(Q,i,r);j>=0;j=P(Q,j,r))out.push(j);return out;};
const lift=A=>A.flatMap(c=>[c.map(v=>2*v),c.map(v=>2*v+1)]);
const anchors=A=>A.map((_,i)=>2*i);
function pivot(Q,L){
  for(let z=Q.length-1;z>=0;z--)if(Q[z][L]>=0)return [z,Q[z][L]];
  return [-1,-1];
}
function boundary(A,X,a,H){
  need(height(A)<=H,'height'); // Above H we allow arbitrary unused physical rows.
  need(a.length===A.length&&X.length===(a.length?a[a.length-1]+2:0),'width');
  const Q=parents(X),B=parents(A),real=new Set(a);
  for(let i=0;i<A.length;i++){
    need(i===0?a[0]===0:a[i]>=a[i-1]+2,'spacing');
    for(let r=0;r<H;r++){
      need(P(Q,a[i]+1,r)===a[i],'twin');
      const want=D(B,i,r).map(j=>a[j]);
      const have=D(Q,a[i],r).filter(j=>real.has(j));
      need(want.join()===have.join(),'chain:'+JSON.stringify({i,r,want,have,A,X,a}));
    }
  }
}
function macro(A,X,a,H,d){
  need(A.length&&d>=0&&d<=2&&Number.isInteger(d),'virtual');
  boundary(A,X,a,H);
  const L=A.length-1,[m,p]=pivot(parents(A),L),T=a[L]+1, events=[];
  const audit={m,p,high:0,chase:0,wide:0};
  function take(k){
    need(X.length&&(k===0||k===1),'primitive');
    X=expand(X,k);events.push(k);
  }
  function trim(w){need(X.length>=w,'length');while(X.length>w)take(0);}
  function expose(target){
    const last=X.length-1;
    for(;;){
      const Q=parents(X),[k,u]=pivot(Q,last);
      need(k>=m&&D(Q,last,m).includes(target),'lost pivot');
      if(k===m&&u===target)return;
      if(k===m)audit.chase++;else audit.high++;
      if(last-u>1)audit.wide++;
      take(1);trim(last+1);
    }
  }
  let next=a.slice(0,L);
  if(d&&m>=0){
    const g=T-a[p];
    expose(a[p]);take(1);
    need(X.length===T+g,'first block');
    for(let i=p;i<L;i++)next.push(a[i]+g);
    if(d===2){
      expose(T);take(1);
      need(X.length===T+2*g-2,'second block');
      for(let i=p;i<L;i++)next.push(a[i]+2*g-1);
    }
  }
  trim(next.length?next[next.length-1]+2:0);
  const B=expand(A,d);
  boundary(B,X,next,H);
  return {A:B,X,a:next,H,events,audit};
}
function boot(h){
  const D3=expand(rawSeed(h+2),2);
  need(D3.length===3&&D3.every((c,i)=>c.length===h+1&&c.every(v=>v===i)),'D3');
  const X=expand(expand(D3,1),1),A=rawSeed(h),a=anchors(A);
  need(X.length===4&&X.every((c,i)=>c.length===h+1&&c[h]===(i%2)&&c.slice(0,h).every(v=>v===i)),'D4 shadow');
  boundary(A,X,a,h);
  return {A,X,a,H:h};
}
module.exports={macro,lift,anchors,boundary,boot};
