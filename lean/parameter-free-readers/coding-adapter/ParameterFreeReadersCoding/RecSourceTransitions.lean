import ParameterFreeReadersCoding.AppCandidateRule
import ParameterFreeReadersCoding.RecRawRuntime
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol)
variable {B : Bank}

def constructorPR (tag n : Nat) : PR n := mk tag (List.ofFn PR.proj)

theorem constructorExact (tag n : Nat) (xs : List Nat) (hn : xs.length=n) :
    (constructorPR tag n).eval (fun j=>xs[j.val]?.getD 0)=pack (tag::xs) := by
  rw [constructorPR,mkEval,List.map_ofFn]
  have he : List.ofFn (fun j : Fin n=>(xs[j.val]?).getD 0)=xs := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i<n
    · rw [List.getElem?_eq_getElem (by simpa using hi),List.getElem_ofFn]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
  change pack (tag::List.ofFn (fun j : Fin n=>(xs[j.val]?).getD 0))=_
  rw [he]

theorem constructorGuardExact (history : PR 2) (p : PR 3) (tag n : Nat)
    (xs : List NTerm) (hxs : xs.length=n) (y : NTerm) (env : Nat→Nat) :
    (graphGuard (constructorPR tag n) xs y).holds (runtimeTruth history p) env ↔
      y.eval env=pack (tag::xs.map (NTerm.eval env)) := by
  unfold graphGuard Guard.holds
  change runtimeTruth history p (graphSymbol (constructorPR tag n)) (y.eval env::xs.map (NTerm.eval env))=true ↔ _
  rw [runtimeParity history p (constructorPR tag n) _ _ (by simpa using hxs),
    constructorExact tag n _ (by simpa using hxs)]

def recNFrame : PR 4 := constructorPR 4 4
def recZFrame : PR 4 := constructorPR 5 4
def recSFrame : PR 3 := constructorPR 6 3
def recAtFrame : PR 5 := constructorPR 7 5
def recNextFrame : PR 4 := constructorPR 8 4
def numeralPR : PR 1 := constructorPR 0 1

def loopOK (i : Nat) (j n z f k : NTerm) : Formula := graphOK i 23 [j,n,z,f,k]

theorem loopOKRename (i : Nat) (j n z f k : NTerm) :
    (loopOK i j n z f k).rename Nat.succ=loopOK i (j.rename Nat.succ)
      (n.rename Nat.succ) (z.rename Nat.succ) (f.rename Nat.succ) (k.rename Nat.succ) :=
  graphOK_shift _ _ _

def recEvalBack (history : PR 2) (p : PR 3) (i n z s : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num n) e q).neg,
        evalOK (codedRuntimeSymbols i) (.num (pack [7,n,z,s])) e k,
        (graphAtom recNFrame [.num z,.num s,e,k] q).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num n,e,q]).neg::graphOK i 11 [.num (pack [7,n,z,s]),e,k]::
      [graphGuard recNFrame [.num z,.num s,e,k] q].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (constructorGuardExact history p 4 4 [.num z,.num s,e,k] rfl q env).mp (hg _ List.mem_cons_self)
  change q.eval env=pack [4,z,s,e.eval env,k.eval env] at hq
  change runtimeTruth history p 11 [pack [7,n,z,s],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 11 [n,e.eval env,q.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,recEvalRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hq]
  split at h2 <;> omega

def recNBack (history : PR 2) (p : PR 3) (i z s : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (v n e k q r : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num z) e r).neg,retOK (codedRuntimeSymbols i) v q,
        (graphAtom recNFrame [.num z,.num s,e,k] q).neg,
        (graphAtom numeralPR [n] v).neg,(graphAtom recZFrame [n,.num s,e,k] r).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num z,e,r]).neg::graphOK i 7 [v,q]::
      [graphGuard recNFrame [.num z,.num s,e,k] q,graphGuard numeralPR [n] v,
        graphGuard recZFrame [n,.num s,e,k] r].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (constructorGuardExact history p 4 4 [.num z,.num s,e,k] rfl q env).mp (hg _ List.mem_cons_self)
  have hv := (constructorGuardExact history p 0 1 [n] rfl v env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hr := (constructorGuardExact history p 5 4 [n,.num s,e,k] rfl r env).mp (hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  change q.eval env=pack [4,z,s,e.eval env,k.eval env] at hq
  change v.eval env=pack [0,n.eval env] at hv
  change r.eval env=pack [5,n.eval env,s,e.eval env,k.eval env] at hr
  change runtimeTruth history p 7 [v.eval env,q.eval env,c]=true at h1
  change runtimeTruth history p 11 [z,e.eval env,r.eval env,d]=true
  rw [truthRet,hq,hv] at h1
  rw [truthStep,h1,recNRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hr]
  split at h2 <;> omega

def recZBack (history : PR 2) (p : PR 3) (i s : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (v n e k r b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num s) e b).neg,retOK (codedRuntimeSymbols i) v r,
       (graphAtom recZFrame [n,.num s,e,k] r).neg,(graphAtom recSFrame [n,v,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num s,e,b]).neg::graphOK i 7 [v,r]::
      [graphGuard recZFrame [n,.num s,e,k] r,graphGuard recSFrame [n,v,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hr := (constructorGuardExact history p 5 4 [n,.num s,e,k] rfl r env).mp (hg _ List.mem_cons_self)
  have hb := (constructorGuardExact history p 6 3 [n,v,k] rfl b env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change r.eval env=pack [5,n.eval env,s,e.eval env,k.eval env] at hr
  change b.eval env=pack [6,n.eval env,v.eval env,k.eval env] at hb
  change runtimeTruth history p 7 [v.eval env,r.eval env,c]=true at h1
  change runtimeTruth history p 11 [s,e.eval env,b.eval env,d]=true
  rw [truthRet,hr] at h1
  rw [truthStep,h1,recZRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hb]
  split at h2 <;> omega

def recSBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (f n z k b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(loopOK i (.num 0) n z f k).neg,retOK (codedRuntimeSymbols i) f b,
        (graphAtom recSFrame [n,z,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 23 [.num 0,n,z,f,k]).neg::graphOK i 7 [f,b]::[graphGuard recSFrame [n,z,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 23 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hb := (constructorGuardExact history p 6 3 [n,z,k] rfl b env).mp (hg _ List.mem_cons_self)
  change b.eval env=pack [6,n.eval env,z.eval env,k.eval env] at hb
  change runtimeTruth history p 7 [f.eval env,b.eval env,c]=true at h1
  change runtimeTruth history p 23 [0,n.eval env,z.eval env,f.eval env,k.eval env,d]=true
  rw [truthRet,hb] at h1
  rw [truthStep,h1,recSRaw] at h2
  apply (truthLoop _ _ _ _ _ _ _ _).mpr
  split at h2 <;> omega

def loopZeroBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (j z f k : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(retOK (codedRuntimeSymbols i) z k).neg,loopOK i j (.num 0) z f k] := by
  change StandardProof B (runtimeTruth history p)
    [(graphOK i 7 [z,k]).neg, graphOK i 23 [j,.num 0,z,f,k]]
  apply backwardGraph i stepSymbol 23 7 _ _ hB hi
  intro env c d l h1 h2
  change runtimeTruth history p 23 [j.eval env,0,z.eval env,f.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 7 [z.eval env,k.eval env,d]=true
  rw [truthLoop] at h1
  rw [truthStep,h1,loopZeroRaw] at h2
  apply (truthRet _ _ _ _ _).mpr
  split at h2 <;> omega

def loopSuccBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (j n z f k v a : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(callOK (codedRuntimeSymbols i) f v a).neg,loopOK i j n.succ z f k,
        (graphAtom numeralPR [j] v).neg,(graphAtom recAtFrame [j,n,z,f,k] a).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 9 [f,v,a]).neg::graphOK i 23 [j,n.succ,z,f,k]::
      [graphGuard numeralPR [j] v,graphGuard recAtFrame [j,n,z,f,k] a].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 23 9 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hv := (constructorGuardExact history p 0 1 [j] rfl v env).mp (hg _ List.mem_cons_self)
  have ha := (constructorGuardExact history p 7 5 [j,n,z,f,k] rfl a env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change v.eval env=pack [0,j.eval env] at hv
  change a.eval env=pack [7,j.eval env,n.eval env,z.eval env,f.eval env,k.eval env] at ha
  change runtimeTruth history p 23 [j.eval env,n.succ.eval env,z.eval env,f.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 9 [f.eval env,v.eval env,a.eval env,d]=true
  rw [truthLoop,NTerm.succ,NTerm.eval_add] at h1
  rw [truthStep,h1,loopSuccRaw] at h2
  apply (truthCall _ _ _ _ _ _).mpr
  rw [hv,ha]
  split at h2 <;> omega

def recAtBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (g j n z f k a b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(callOK (codedRuntimeSymbols i) g z b).neg,retOK (codedRuntimeSymbols i) g a,
       (graphAtom recAtFrame [j,n,z,f,k] a).neg,(graphAtom recNextFrame [j,n,f,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 9 [g,z,b]).neg::graphOK i 7 [g,a]::
      [graphGuard recAtFrame [j,n,z,f,k] a,graphGuard recNextFrame [j,n,f,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 9 _ _ _ hB hi
  intro env c d l hg h1 h2
  have ha := (constructorGuardExact history p 7 5 [j,n,z,f,k] rfl a env).mp (hg _ List.mem_cons_self)
  have hb := (constructorGuardExact history p 8 4 [j,n,f,k] rfl b env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change a.eval env=pack [7,j.eval env,n.eval env,z.eval env,f.eval env,k.eval env] at ha
  change b.eval env=pack [8,j.eval env,n.eval env,f.eval env,k.eval env] at hb
  change runtimeTruth history p 7 [g.eval env,a.eval env,c]=true at h1
  change runtimeTruth history p 9 [g.eval env,z.eval env,b.eval env,d]=true
  rw [truthRet,ha] at h1
  rw [truthStep,h1,recAtRaw] at h2
  apply (truthCall _ _ _ _ _ _).mpr
  rw [hb]
  split at h2 <;> omega

def recNextBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (z j n f k b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(loopOK i j.succ n z f k).neg,retOK (codedRuntimeSymbols i) z b,
        (graphAtom recNextFrame [j,n,f,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 23 [j.succ,n,z,f,k]).neg::graphOK i 7 [z,b]::[graphGuard recNextFrame [j,n,f,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 23 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hb := (constructorGuardExact history p 8 4 [j,n,f,k] rfl b env).mp (hg _ List.mem_cons_self)
  change b.eval env=pack [8,j.eval env,n.eval env,f.eval env,k.eval env] at hb
  change runtimeTruth history p 7 [z.eval env,b.eval env,c]=true at h1
  change runtimeTruth history p 23 [j.succ.eval env,n.eval env,z.eval env,f.eval env,k.eval env,d]=true
  rw [truthRet,hb] at h1
  rw [truthStep,h1,recNextRaw] at h2
  apply (truthLoop _ _ _ _ _ _ _ _).mpr
  rw [NTerm.succ,NTerm.eval_add]
  split at h2 <;> omega

#print axioms recEvalBack
#print axioms recNBack
#print axioms recZBack
#print axioms recSBack
#print axioms loopZeroBack
#print axioms loopSuccBack
#print axioms recAtBack
#print axioms recNextBack
end ParameterFreeReaders.Buchholz.ID.Candidates
