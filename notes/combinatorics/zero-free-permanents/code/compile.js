"use strict";
// Inputs and outputs are twice the actual entries. Intermediate sparse entries are four times their actual entries.
const seeds = Object.freeze({
  3: "hhmmpmmmm",
  4: "mhmmhhhpmmmhppmm",
  5: "pppmppphhhpmmmhphpmpphmpm",
  6: "pphhhmpppphmmpmppmhhhphmphpmmpmppmpp",
  7: "mpphmmhmmpmphmmhphhpmmppphmhpmppphphhmhmmhhhhhmhm",
  8: "mppmhhphhhmmhmhhmmphhhphhhphmpmphphmmmphhpppmhhppphmhppmhhhpmmhh",
  9: "phmhphpmphmmpmhmhhmmmhmmphhpmphhpppphmhpmpmpppmmmmhpmmmpmmpmhphphmmhhmphmmmhmhmhm",
  10: "ppmhmhhhmhpmhmhhmhmmmhmpmhpmmhmpmpmpphmhpphppmhhpmpmppppmppmpmpphphmpmhhhpmppmpmphpmhhpphpppphphmhhp",
  11: "hhphhpphhhpmhmmhhhhppmphmmhhphhmpmmhhmhmppmhhhhmpmppmhhpphphpmphhmmmmhmhpmhhmhhmmppmmhhhmhpmhmppphpmpmphhhphpmppmpmmmmmmm",
  12: "hphhmhmmhhpphmhmppppmpmhhphmmpphhmmhhmhmpmhmhpphpmpmpmhhpphmphpphhppmhhmmhhhhmhphmmpmpmhpmpphpmhhmhpmhhpmpmppphmhmphhmmpmphpphpmmhhpmhhmmpmpphhm",
  13: "pmphphmphhphhphmphmpmpmhmhmmhpphphmphmpppmmmphmphhppmhhmpmphmhpppmhpmpppmpppphmpmhhmmphmhpphhhphmmpppppmpphpphpmpppmhmhpphhmphhpmmmhhpmhmphhmhmhpppppmhhmmmpphpmmhmppmhmp",
  14: "mhmmpmmpppmpmhmmpphpmpmhppmphhpphmphpmmpmmhhmphmpphmphhmmhpmmpppmhpmmmmhmhppmmhhhmhhmmmhphmphpmpmhpppmmpphhhpmpmmmmpppphhpmpphmppmphmmpphmphpmphhhppmmpmhhpppmpmppmmpmpmpppmpmphppmpmmhmhhmpmpmhmmph",
  15: "mmhhmmpphhmphpmhmmmmpphhmhpmmhhphppmpphpmhmmmpmmphpphpphhmhhmpmpmpppmhhmhhpmpphpmmmhmhhpmpmpphhmppmmhhphpphmmphpmmmpmhmmphpmhpmmmhphmppphhhpphhmpphphpphhhhhpmphhmmmpmmmmhmmpphmphmmpmpmhpmmppmhhhmhhppmpmhhhhmpphmmmhmhhmmmhpmhp",
});
function cover(A) {
  const d=A.length, adj=A.map(row=>row.flatMap((x,j)=>x===1?[j]:[]));
  const mate=Array(d).fill(-1);
  function augment(i,v) {
    for (const j of adj[i]) if (!v[j]) {
      v[j]=true;
      if(mate[j]===-1||augment(mate[j],v)){mate[j]=i;return true;}
    }
    return false;
  }
  for(let i=0;i<d;i++) augment(i,Array(d).fill(false));
  const used=new Set(mate), left=new Set(), right=new Set(), queue=[];
  for(let i=0;i<d;i++) if(!used.has(i)){left.add(i);queue.push(i);}
  for(let k=0;k<queue.length;k++) {
    const i=queue[k];
    for(const j of adj[i]) if(mate[j]!==i&&!right.has(j)) {
      right.add(j);
      if(mate[j]!==-1&&!left.has(mate[j])) {left.add(mate[j]);queue.push(mate[j]);}
    }
  }
  return [Array.from({length:d},(_,i)=>i).filter(i=>!left.has(i)),[...right].sort((a,b)=>a-b)];
}
function split(A) {
  const d=A.length,[rs,cs]=cover(A), m=d+rs.length+cs.length;
  const R=Array.from({length:m},()=>Array(m).fill(0));
  const rowCopy=new Map(rs.map((i,k)=>[i,d+k])), colCopy=new Map(cs.map((j,k)=>[j,d+rs.length+k]));
  rs.forEach((i,k)=>{const j=d+k;R[i][j]=4;R[d+k][j]=4});
  cs.forEach((j,k)=>{const i=d+rs.length+k;R[i][j]=4;R[i][d+rs.length+k]=4});
  for(let i=0;i<d;i++)for(let j=0;j<d;j++) {
    const x=A[i][j];
    if(x!==1){R[i][j]=2*x;continue;}
    R[i][j]=1;
    if(rowCopy.has(i)) R[rowCopy.get(i)][j]=1;
    else if(colCopy.has(j)) R[i][colCopy.get(j)]=1;
    else throw Error("internal vertex-cover error");
  }
  return R;
}
function cycle(S,F) {
  const n=F.length,A=[],row=f=>Array.from({length:4*n},(_,c)=>f(Math.floor(c/4),(c%4<2)?1:-1,c%2?-1:1));
  A.push(row((j,u,v)=>2*(j===0?(n%2?-1:1)*u*v:u)));
  for(let i=0;i<n-1;i++) A.push(row((j,u,v)=>{
    const s=j===0?0:S[i][j-1];
    return s===0?2:s===1?(3+u*v)/2:s*u*v/2;
  }));
  for(let i=0;i<n;i++)for(const h of [1,-1])A.push(row((j,u,v)=>j===i?(3+h*u)/2:j===(i+n-1)%n?(3+h*v)/2:2));
  for(let i=0;i<n;i++)A.push(row(j=>F[i][j]));
  return A;
}
function filler(n) {
  if(seeds[n]) {
    const val={m:-2,h:1,p:2}, s=seeds[n];
    return Array.from({length:n},(_,i)=>[...s.slice(n*i,n*i+n)].map(c=>val[c]));
  }
  if(n%4!==0||n<12)throw Error("unsupported filler order");
  const m=n/4;
  const I=Array.from({length:m-1},(_,i)=>Array.from({length:m-1},(_,j)=>i===j?4:0));
  return cycle(I,filler(m));
}
function compiler(A) {
  if(!Array.isArray(A)||!A.length||A.some(r=>!Array.isArray(r)||r.length!==A.length||r.some(x=>![-2,0,1,2].includes(x))))
    throw Error("expected a nonempty square matrix with entries -2, 0, 1 or 2");
  if(A.length===1)return A[0][0]===0?[[2,2],[2,-2]]:[[A[0][0]]];
  const R=split(A), m=R.length;
  let n=Infinity;
  for(let b=3;b<=15;b++) {
    let N=b;
    while(N<m+1)N*=4;
    n=Math.min(n,N);
  }
  const S=Array.from({length:n-1},(_,i)=>Array.from({length:n-1},(_,j)=>i<m&&j<m?R[i][j]:i===j?4:0));
  return cycle(S,filler(n));
}
module.exports={compiler};
if(require.main===module) {
 const arg=JSON.parse(require("node:fs").readFileSync(0,"utf8"));
 process.stdout.write(JSON.stringify(compiler(arg))+"\n");
}
