'use strict';
const assert = require('node:assert/strict');

function bit(mask,i) { return (mask >> i) & 1; }
function color(a,b) { return a[1] ^ b[1] ^ (a[0] & b[0]); }
function maltsev(a,b,c) {
  if (a === b) return c;
  if (b === c) return a;
  throw new Error('undefined Maltsev coordinate');
}
function pairFrom(x) { return [bit(x,0), bit(x,1)]; }
function label(x) { return x[0] + 2*x[1]; }
function mapped(s,a,t,b) { return [s[0]^a,s[1]^b^(t&s[0])]; }

let cornerCases = 0, affineAssignments = 0;
for (let i=0;i<4;i++) for (let j=0;j<4;j++) {
  const x=pairFrom(i),y=pairFrom(j);
  const x1=[x[0]^1,x[1]^1^y[0]], y1=[y[0]^1,y[1]^1^x[0]];
  for (let f=1;f<=3;f++) {
    const X=(f&1)?x1:x, Y=(f&2)?y1:y;
    assert.equal(color(X,Y),color(x,y)^1);
    const ax=bit(f,0),ay=bit(f,1), bx=X[1]^x[1]^(ay&x[0]),by=Y[1]^y[1]^(ax&y[0]);
    assert.deepEqual(mapped(x,ax,ay,bx),X);assert.deepEqual(mapped(y,ay,ax,by),Y);
    cornerCases++;
  }
  assert.equal(maltsev(label(x1),label(x1),label(x)),label(x));
  assert.equal(maltsev(label(y),label(y1),label(y1)),label(y));
}
for (let a=0;a<4;a++) for (let b=0;b<16;b++) {
  let parity=0;
  for (let i=0;i<4;i++) {
    const j=(i+1)%4, ax=bit(a,i%2),ay=bit(a,j%2),bx=bit(b,i),by=bit(b,j);
    const expected=bx^by^(ax&ay);
    parity^=expected;
    for(let s=0;s<4;s++) for(let t=0;t<4;t++) {
      const x=pairFrom(s),y=pairFrom(t);
      assert.equal(color(mapped(x,ax,ay,bx),mapped(y,ay,ax,by))^color(x,y),expected);
      affineAssignments++;
    }
  }
  assert.equal(parity,0);
}

function graph(r,n) {
  const d=2*(r-2), macroCount=n**d, N=4*macroCount, edges=[], adj=Array.from({length:N},()=>[]);
  const add=(x,y)=>{const i=edges.length;edges.push([x,y]);adj[x].push([y,i]);adj[y].push([x,i]);};
  const coord=(q,i)=>Math.floor(q/n**i)%n;
  for(let q=0;q<macroCount;q++) {
    for(let p=0;p<4;p++)add(4*q+p,4*q+(p+1)%4);
    for(let i=0;i<d;i++) {
      const other=q+(coord(q,i)===n-1?1-n:1)*n**i;
      const p=Math.floor(2*i/(r-2)),s=Math.floor((2*i+1)/(r-2));
      add(4*q+p,4*other+s);
    }
  }
  assert.equal(new Set(edges.map(([x,y])=>Math.min(x,y)+','+Math.max(x,y))).size,edges.length);
  assert(adj.every(x=>x.length===r));
  return {r,n,d,N,edges,adj,coord};
}
function explore(G,removed,start,seen,ids,id=1) {
  const S=[start];seen[start]=id;
  for(let t=0;t<S.length;t++) for(const [y,e] of G.adj[S[t]]) if(!removed[e]&&seen[y]!==id) {
    if(ids)ids[y]=id;
    seen[y]=id;S.push(y);
  }
  return S.length;
}
const G=graph(3,5),removed=new Uint8Array(G.edges.length),seen=new Int32Array(G.N);
let cutChecks=0,seq=0;
function checkCut() {
  // At least one unblocked edge survives at vertex 0 or choose another start.
  let start=0;while(G.adj[start].every(([,i])=>removed[i]))start++;
  const size=explore(G,removed,start,seen,null,++seq);
  assert(size===G.N||size===G.N-1);
  cutChecks++;
}
function visit(depth,first) {
  checkCut();
  if(depth===0)return;
  for(let i=first;i<G.edges.length;i++) {
    removed[i]=1;visit(depth-1,i+1);removed[i]=0;
  }
}
visit(3,0);

let seed=0x25341, highwayChecks=0;
function random(n) { seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n; }
for(const [r,n,k] of [[3,13,6],[4,5,2],[5,5,2]]) {
  const H=graph(r,n), R=new Uint8Array(H.edges.length), V=new Int32Array(H.N);
  for(let q=0;q<24;q++) {
    R.fill(0);V.fill(0);
    const dirty=Array.from({length:H.d},()=>new Set());
    for(let j=0;j<k;j++) {
      const e=random(H.edges.length);R[e]=1;
      for(const x of H.edges[e]) for(let z=0;z<H.d;z++) dirty[z].add(H.coord(x>>2,z));
    }
    function clean(x) { return dirty.some((D,z)=>!D.has(H.coord(x>>2,z))); }
    let root=0;while(!clean(root))root++;
    const s=explore(H,R,root,V,null,1);
    assert(H.N-s<=4*dirty.reduce((a,D)=>a*D.size,1));
    for(let i=0;i<H.N;i++) if(clean(i))assert.equal(V[i],1);
    highwayChecks++;
  }
}
console.log('0256 controls: '+cornerCases+' local corner repairs; '+affineAssignments+' affine parity assignments; '+cutChecks+' small edge cuts; '+highwayChecks+' highway placements');
