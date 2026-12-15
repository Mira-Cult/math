'use strict';
// Exact Goucher expansion at every physical step. No use of the X/R rewrite.
const {rawSeed,parents,expand}=require('./z2-bm4-xr.cjs');
const need=(x,s='check')=>{if(!x)throw Error(s);};
const height=A=>A[0]?.length??0;
const value=(A,i,r)=>A[i]?.[r]??0;
const parent=(P,i,r)=>P[r]?.[i]??-1;
const doubled=A=>A.map(c=>c.flatMap(x=>[x,x]));
function pivot(P,L){
  for(let z=P.length-1;z>=0;z--)if(P[z][L]>=0)return [z,P[z][L]];
  return [-1,-1];
}
function boundary(A,X){
  need(A.length===X.length,'width');
  const P=parents(A),Q=parents(X);
  for(let r=0;r<Math.max(height(A),Math.ceil(height(X)/2));r++)for(let i=0;i<A.length;i++){
    need(value(A,i,r)===value(X,i,2*r+1),'value');
    need(parent(P,i,r)===parent(Q,i,2*r+1),'parent');
  }
}
function macro(A,X,d){
  need(A.length&&d>=0&&d<=3&&Number.isInteger(d),'virtual');
  boundary(A,X);
  const events=[],L=A.length-1,[m,p]=pivot(parents(A),L),b=L-p,s=2*m+1,r=s-1;
  const audit={m,p,b,initial:0,hidden:0,chase:0,widePeel:0,firstHigh:0};
  function take(k){
    need(X.length>0&&[0,1,2].includes(k),'primitive');
    X=expand(X,k);events.push(k);
  }
  function trim(width){need(X.length>=width,'trim');while(X.length>width)take(0);}
  function expose(level,target,phase){
    const last=X.length-1;
    for(;;){
      const Q=parents(X),[k,u]=pivot(Q,last);
      need(k>=level,'height');
      let j=last;
      while(j>target)j=parent(Q,j,level);
      need(j===target,'lost target');
      if(k===level&&u===target)return;
      need(k>level||u>target,'premature');
      if(k===level)audit.chase++;else audit[phase]++;
      if(last-u>1)audit.widePeel++;
      const old=X;take(1);trim(last+1);
      const S=parents(X);
      for(let t=0;t<k;t++){
        need(parent(Q,last,t)===parent(S,last,t),'peel parent');
        need(value(old,last,t)===value(X,last,t),'peel value');
      }
      need(parent(S,last,k)===parent(Q,u,k)&&parent(S,last,k)<u,'peel decrease');
    }
  }
  if(d===0||m<0)take(0);
  else{
    expose(s,p,'initial');
    if(d<=2)take(d);
    else{
      take(2);trim(p+2*b+1);
      if(pivot(parents(X),X.length-1)[0]>r)audit.firstHigh++;
      expose(r,p+b,'hidden');
      take(2);
    }
  }
  const B=expand(A,d);
  boundary(B,X);
  return {A:B,X,events,audit};
}
module.exports={macro,doubled,boundary};
