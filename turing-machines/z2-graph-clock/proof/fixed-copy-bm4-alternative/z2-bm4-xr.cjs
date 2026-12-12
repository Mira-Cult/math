'use strict';
// Standalone. Goucher fd800eccc0d345f9d23dddbe86781d92c0de86b0,
// Z2BM4/Source/Foundation/BMS/Reference.lean, Git blob 00ffe317d34b3a6dd84a012b323ec3c70bd2ce5f.
const need=(x,why='check')=>{ if(!x) throw new Error(why); };
const count=(word,c)=>word.split(c).length-1;
const seed=h=>'##X'+'R'.repeat(h);
const terms=s=>s===''?[]:s.slice(1).split('#');
const pack=C=>C.map(x=>'#'+x).join('');
const valid=s=>/^(?:#(?:X(?:X|R)*)?)*$/.test(s)&&terms(s).every((w,i)=>count(w,'X')===i);

// The rewrite reads the serial word alone (d is the true expansion index).
// Optional mutation flags are used only as negative tests.
function rewrite(s,d,mutation=''){
  need(Number.isSafeInteger(d)&&d>=0&&valid(s),'input');
  const C=terms(s), L=C.length-1;
  if(L<0) return {out:'',op:'empty'};
  const top=C[L].lastIndexOf('R');
  if(d===0||top<0) return {out:pack(C.slice(0,L)),op:'pop'};
  const prefix=C[L].slice(0,top);
  const b=count(prefix,'X'), m=count(prefix,'R'), p=L-b;
  need(b>0&&p>=0,'positive cut');
  let skip=mutation==='off-by-one'?m+1:m, tail='';
  for(const c of C[p]) if(c==='R'&&skip>0) --skip; else tail+=c;
  const trim=C[L].length-top-1;
  C[L]=prefix+tail;
  const prepared=pack(C);
  for(let q=0;q<d;q++)for(let j=1;j<=b;j++){
    if(q+1===d&&j===b&&mutation!=='extra-clone')break;
    const i=p+q*b+j, src=C[i];
    need(C.length===i+b,'cyclic frontier');
    let split=0, x=0;
    while(split<src.length){
      if(src[split]==='X'){if(x===j)break; x++;}
      split++;
      if(mutation==='early-insert'&&x===j)break;
    }
    need(x===j,'enough X');
    C.push(src.slice(0,split)+'X'.repeat(b)+src.slice(split));
  }
  return {out:pack(C),op:'copy',L,p,b,m,trim,prepared};
}

// Independent ordinary numeric reference. The rewrite above never sees A or P.
// Each P[r][i] is the greatest eligible strictly smaller entry's index or -1.
const rawSeed=h=>[Array(h).fill(0),Array(h).fill(1)];
function chain(P,i){
  const a=[];
  for(let j=P[i];j>=0;j=P[j])a.push(j);
  return a;
}
function parents(A){
  const P=[];
  for(let r=0;r<(A[0]?.length??0);r++){
    P.push(A.map((col,i)=>{
      const eligible=r===0?null:chain(P[r-1],i);
      for(let j=i-1;j>=0;j--)
        if((!eligible||eligible.includes(j))&&A[j][r]<col[r])return j;
      return -1;
    }));
  }
  return P;
}
function expand(A,d){
  const P=parents(A), L=A.length-1;
  if(L<0)return [];
  let m=P.length-1;
  while(m>=0&&P[m][L]<0)m--;
  const B=A.slice(0,m<0?L:P[m][L]);
  if(m>=0){
    const p=P[m][L];
    for(let k=0;k<=d;k++)for(let i=p;i<L;i++){
      B.push(A[i].map((v,r)=>{
        const up=r<m&&(i===p||chain(P[r],i).includes(p));
        return up?v+k*Math.max(0,A[L][r]-A[p][r]):v;
      }));
    }
  }
  let h=B[0]?.length??0;
  while(h&&B.every(c=>c[h-1]===0))--h;
  return B.map(c=>c.slice(0,h));
}
function encode(A){
  const P=parents(A);
  return pack(A.map((c,i)=>{
    const bins=Array(i).fill('X');
    let prev=i;
    for(const row of P){
      const p=row[i];
      need(prev>=p,'parents are nonincreasing');
      if(p>=0)bins[i-p-1]+='R';
      prev=p;
    }
    return bins.join('');
  }));
}

module.exports={seed,terms,pack,valid,rewrite,rawSeed,parents,expand,encode};
