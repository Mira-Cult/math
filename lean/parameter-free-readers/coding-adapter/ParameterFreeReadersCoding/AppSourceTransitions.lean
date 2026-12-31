import ParameterFreeReadersCoding.GuardedGraphSource
import ParameterFreeReadersCoding.CandidateDraw
import ParameterFreeReadersCoding.RawRuntimeClauses
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol)
variable {B : Bank}

def argFramePR : PR 3 := mk 1 [.proj 0,.proj 1,.proj 2]
def fnFramePR : PR 2 := mk 2 [.proj 0,.proj 1]
def graphGuard {n : Nat} (p : PR n) (xs : List NTerm) (y : NTerm) : Guard := ⟨graphSymbol p,y::xs,true⟩

theorem argFrameGuardExact (history : PR 2) (p : PR 3) (x e k q : NTerm) (ρ : Nat→Nat) :
    (graphGuard argFramePR [x,e,k] q).holds (runtimeTruth history p) ρ ↔ q.eval ρ=pack [1,x.eval ρ,e.eval ρ,k.eval ρ] := by
  unfold graphGuard Guard.holds
  change runtimeTruth history p (graphSymbol argFramePR) (q.eval ρ::[x.eval ρ,e.eval ρ,k.eval ρ])=true ↔ _
  rw [runtimeParity history p argFramePR _ _ rfl]
  rw [argFramePR,mkEval]; rfl

theorem fnFrameGuardExact (history : PR 2) (p : PR 3) (v k q : NTerm) (ρ : Nat→Nat) :
    (graphGuard fnFramePR [v,k] q).holds (runtimeTruth history p) ρ ↔ q.eval ρ=pack [2,v.eval ρ,k.eval ρ] := by
  unfold graphGuard Guard.holds
  change runtimeTruth history p (graphSymbol fnFramePR) (q.eval ρ::[v.eval ρ,k.eval ρ])=true ↔ _
  rw [runtimeParity history p fnFramePR _ _ rfl]
  rw [fnFramePR,mkEval]; rfl

/-- Source of evaluation of application, guarded by the actual
primitive-recursive argument-frame constructor. -/
def appEvalBack (history : PR 2) (p : PR 3) (i f x : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num f) e q).neg,
       evalOK (codedRuntimeSymbols i) (.num (pack [3,f,x])) e k,
       (graphAtom argFramePR [.num x,e,k] q).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num f,e,q]).neg::graphOK i 11 [.num (pack [3,f,x]),e,k]::
      [graphGuard argFramePR [.num x,e,k] q].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (argFrameGuardExact history p (.num x) e k q env).mp (hg _ List.mem_cons_self)
  change q.eval env=pack [1,x,e.eval env,k.eval env] at hq
  change runtimeTruth history p 11 [pack [3,f,x],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 11 [f,e.eval env,q.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,appEvalRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hq]
  split at h2 <;> omega

/-- Source of returning the evaluated function to its argument frame. -/
def appArgBack (history : PR 2) (p : PR 3) (i x : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (v e k q b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num x) e b).neg,retOK (codedRuntimeSymbols i) v q,
       (graphAtom argFramePR [.num x,e,k] q).neg,(graphAtom fnFramePR [v,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num x,e,b]).neg::graphOK i 7 [v,q]::
      [graphGuard argFramePR [.num x,e,k] q,graphGuard fnFramePR [v,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (argFrameGuardExact history p (.num x) e k q env).mp (hg _ List.mem_cons_self)
  have hb := (fnFrameGuardExact history p v k b env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change runtimeTruth history p 7 [v.eval env,q.eval env,c]=true at h1
  change runtimeTruth history p 11 [x,e.eval env,b.eval env,d]=true
  rw [truthRet,hq] at h1
  change c=pack [1,v.eval env,pack [1,x,e.eval env,k.eval env]] at h1
  rw [truthStep,h1,appArgRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hb]
  split at h2 <;> omega

/-- Source of returning the evaluated argument to its function frame. -/
def appFnBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (v a k b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(callOK (codedRuntimeSymbols i) v a k).neg,retOK (codedRuntimeSymbols i) a b,
       (graphAtom fnFramePR [v,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 9 [v,a,k]).neg::graphOK i 7 [a,b]::[graphGuard fnFramePR [v,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 9 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hb := (fnFrameGuardExact history p v k b env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 7 [a.eval env,b.eval env,c]=true at h1
  change runtimeTruth history p 9 [v.eval env,a.eval env,k.eval env,d]=true
  rw [truthRet,hb] at h1
  rw [truthStep,h1,appFnRaw] at h2
  apply (truthCall _ _ _ _ _ _).mpr
  split at h2 <;> omega

#print axioms appEvalBack
#print axioms appArgBack
#print axioms appFnBack
end ParameterFreeReaders.Buchholz.ID.Candidates
