import ParameterFreeReadersCoding.CandidateRuleComposition
import ParameterFreeReadersCoding.RawRuntimeClauses
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB Aperture.Code
open PRSource (graphAtom graphSymbol)
variable {B : Bank}

def lamValuePR : PR 2 := mk 1 [.proj 0,.proj 1]
def envConsPR : PR 2 := inc (pair (.proj 0) (.proj 1))

theorem lamValueGuardExact (history : PR 2) (p : PR 3) (t : Nat) (e v : NTerm) (ρ : Nat→Nat) :
    (graphGuard lamValuePR [.num t,e] v).holds (runtimeTruth history p) ρ ↔ v.eval ρ=pack [1,t,e.eval ρ] := by
  unfold graphGuard Guard.holds
  change runtimeTruth history p (graphSymbol lamValuePR) [v.eval ρ,t,e.eval ρ]=true ↔ _
  rw [runtimeParity history p lamValuePR _ _ rfl]
  rw [lamValuePR,mkEval]; rfl

theorem envConsGuardExact (history : PR 2) (p : PR 3) (a e e' : NTerm) (ρ : Nat→Nat) :
    (graphGuard envConsPR [a,e] e').holds (runtimeTruth history p) ρ ↔
      e'.eval ρ=Aperture.Batch.encode (a.eval ρ) (e.eval ρ)+1 := by
  unfold graphGuard Guard.holds
  change runtimeTruth history p (graphSymbol envConsPR) [e'.eval ρ,a.eval ρ,e.eval ρ]=true ↔ _
  rw [runtimeParity history p envConsPR _ _ rfl]
  rw [envConsPR,runInc,runPair]; rfl

def lamEvalBack (history : PR 2) (p : PR 3) (i t : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (e k v : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(retOK (codedRuntimeSymbols i) v k).neg,evalOK (codedRuntimeSymbols i) (.num (pack [2,t])) e k,
       (graphAtom lamValuePR [.num t,e] v).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 7 [v,k]).neg::graphOK i 11 [.num (pack [2,t]),e,k]::[graphGuard lamValuePR [.num t,e] v].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 7 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hv := (lamValueGuardExact history p t e v env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 11 [pack [2,t],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 7 [v.eval env,k.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,lamEvalRaw] at h2
  apply (truthRet _ _ _ _ _).mpr
  rw [hv]
  split at h2 <;> omega

def lamCallBack (history : PR 2) (p : PR 3) (i t : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (e v a k e' : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num t) e' k).neg,callOK (codedRuntimeSymbols i) v a k,
       (graphAtom lamValuePR [.num t,e] v).neg,(graphAtom envConsPR [a,e] e').neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num t,e',k]).neg::graphOK i 9 [v,a,k]::
      [graphGuard lamValuePR [.num t,e] v,graphGuard envConsPR [a,e] e'].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 9 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hv := (lamValueGuardExact history p t e v env).mp (hg _ List.mem_cons_self)
  have he := (envConsGuardExact history p a e e' env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change runtimeTruth history p 9 [v.eval env,a.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 11 [t,e'.eval env,k.eval env,d]=true
  rw [truthCall,hv] at h1
  rw [truthStep,h1,lamCallRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [he]
  split at h2 <;> omega

def lamShapeClause (history : PR 2) (p : PR 3) (t : Nat) (e v : NTerm) :
    StandardProof B (runtimeTruth history p) [.arith 3 [v] true,(graphAtom lamValuePR [.num t,e] v).neg] := by
  apply StandardProof.arithmeticClause
  · intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl <;> trivial
  · intro env
    cases hg : runtimeTruth history p (graphSymbol lamValuePR) [v.eval env,t,e.eval env]
    · exact ⟨graphSymbol lamValuePR,[v,.num t,e],false,by simp [graphAtom,Formula.neg],hg⟩
    · have hv := (lamValueGuardExact history p t e v env).mp hg
      refine ⟨3,[v],true,by simp,?_⟩
      change runtimeTruth history p 3 [v.eval env]=true
      rw [show 3=2*1+1 by decide,runtimeTruthOdd]
      simp [runtimeExtra,hv,unpack_pack]

#print axioms lamEvalBack
#print axioms lamCallBack
#print axioms lamShapeClause
end ParameterFreeReaders.Buchholz.ID.Candidates
