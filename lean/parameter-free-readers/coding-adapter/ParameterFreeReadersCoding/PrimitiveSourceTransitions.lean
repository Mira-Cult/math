import ParameterFreeReadersCoding.CandidateRuleComposition
import ParameterFreeReadersCoding.PrimitiveRawClauses
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol)
variable {B : Bank}

def primLFramePR : PR 4 := mk 9 [.proj 0,.proj 1,.proj 2,.proj 3]
def primRFramePR : PR 3 := mk 10 [.proj 0,field 1 (.proj 1),.proj 2]
def primValuePR (p : PR 3) : PR 3 := mk 0 [three p (.proj 0) (field 1 (.proj 1)) (field 1 (.proj 2))]

theorem primLGuardExact (history : PR 2) (p : PR 3) (c u : Nat) (e k q : NTerm) (ρ : Nat→Nat) :
    (graphGuard primLFramePR [.num c,.num u,e,k] q).holds (runtimeTruth history p) ρ ↔ q.eval ρ=pack [9,c,u,e.eval ρ,k.eval ρ] := by
  unfold graphGuard Guard.holds
  change runtimeTruth history p (graphSymbol primLFramePR) [q.eval ρ,c,u,e.eval ρ,k.eval ρ]=true ↔ _
  rw [runtimeParity history p primLFramePR _ _ rfl]
  rw [primLFramePR,mkEval]; rfl

theorem primRGuardExact (history : PR 2) (p : PR 3) (c : Nat) (v k q : NTerm) (ρ : Nat→Nat) :
    (graphGuard primRFramePR [.num c,v,k] q).holds (runtimeTruth history p) ρ ↔
      q.eval ρ=pack [10,c,((unpack (v.eval ρ))[1]?).getD 0,k.eval ρ] := by
  unfold graphGuard Guard.holds
  change runtimeTruth history p (graphSymbol primRFramePR) [q.eval ρ,c,v.eval ρ,k.eval ρ]=true ↔ _
  rw [runtimeParity history p primRFramePR _ _ rfl]
  rw [primRFramePR,mkEval]
  simp only [List.map_cons,List.map_nil,fieldEval]; rfl

theorem primValueGuardExact (history : PR 2) (p : PR 3) (c : Nat) (v w z : NTerm) (ρ : Nat→Nat) :
    (graphGuard (primValuePR p) [.num c,v,w] z).holds (runtimeTruth history p) ρ ↔
      z.eval ρ=pack [0,dispatch p c (((unpack (v.eval ρ))[1]?).getD 0) (((unpack (w.eval ρ))[1]?).getD 0)] := by
  unfold graphGuard Guard.holds
  change runtimeTruth history p (graphSymbol (primValuePR p)) [z.eval ρ,c,v.eval ρ,w.eval ρ]=true ↔ _
  rw [runtimeParity history p (primValuePR p) _ _ rfl]
  rw [primValuePR,mkEval]
  simp only [List.map_cons,List.map_nil,runThree,fieldEval,dispatch]; rfl

def primEvalBack (history : PR 2) (p : PR 3) (i c t u : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num t) e q).neg,
       evalOK (codedRuntimeSymbols i) (.num (pack [8,c,t,u])) e k,
       (graphAtom primLFramePR [.num c,.num u,e,k] q).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num t,e,q]).neg::graphOK i 11 [.num (pack [8,c,t,u]),e,k]::
      [graphGuard primLFramePR [.num c,.num u,e,k] q].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 11 _ _ _ hB hi
  intro env x d l hg h1 h2
  have hq := (primLGuardExact history p c u e k q env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 11 [pack [8,c,t,u],e.eval env,k.eval env,x]=true at h1
  change runtimeTruth history p 11 [t,e.eval env,q.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,primEvalRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hq]
  split at h2 <;> omega

def primLeftBack (history : PR 2) (p : PR 3) (i c u : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (v e k q b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num u) e b).neg,retOK (codedRuntimeSymbols i) v q,
       (graphAtom primLFramePR [.num c,.num u,e,k] q).neg,(graphAtom primRFramePR [.num c,v,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num u,e,b]).neg::graphOK i 7 [v,q]::
      [graphGuard primLFramePR [.num c,.num u,e,k] q,graphGuard primRFramePR [.num c,v,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 11 _ _ _ hB hi
  intro env x d l hg h1 h2
  have hq := (primLGuardExact history p c u e k q env).mp (hg _ List.mem_cons_self)
  have hb := (primRGuardExact history p c v k b env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change runtimeTruth history p 7 [v.eval env,q.eval env,x]=true at h1
  change runtimeTruth history p 11 [u,e.eval env,b.eval env,d]=true
  rw [truthRet,hq] at h1
  rw [truthStep,h1,primLeftRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hb]
  split at h2 <;> omega

def primRightBack (history : PR 2) (p : PR 3) (i c : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (v w k b z : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(retOK (codedRuntimeSymbols i) z k).neg,retOK (codedRuntimeSymbols i) w b,
       (graphAtom primRFramePR [.num c,v,k] b).neg,(graphAtom (primValuePR p) [.num c,v,w] z).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 7 [z,k]).neg::graphOK i 7 [w,b]::
      [graphGuard primRFramePR [.num c,v,k] b,graphGuard (primValuePR p) [.num c,v,w] z].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 7 _ _ _ hB hi
  intro env x d l hg h1 h2
  have hb := (primRGuardExact history p c v k b env).mp (hg _ List.mem_cons_self)
  have hz := (primValueGuardExact history p c v w z env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change runtimeTruth history p 7 [w.eval env,b.eval env,x]=true at h1
  change runtimeTruth history p 7 [z.eval env,k.eval env,d]=true
  rw [truthRet,hb] at h1
  rw [truthStep,h1,primRightRaw] at h2
  apply (truthRet _ _ _ _ _).mpr
  rw [hz]
  split at h2 <;> omega

def primValueShape (history : PR 2) (p : PR 3) (c : Nat) (v w z : NTerm) :
    StandardProof B (runtimeTruth history p) [.arith 1 [z] true,(graphAtom (primValuePR p) [.num c,v,w] z).neg] := by
  apply StandardProof.arithmeticClause
  · intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl <;> trivial
  · intro env
    cases hg : runtimeTruth history p (graphSymbol (primValuePR p)) [z.eval env,c,v.eval env,w.eval env]
    · exact ⟨graphSymbol (primValuePR p),[z,.num c,v,w],false,by simp [graphAtom,Formula.neg],hg⟩
    · have hz := (primValueGuardExact history p c v w z env).mp hg
      refine ⟨1,[z],true,by simp,?_⟩
      change runtimeTruth history p 1 [z.eval env]=true
      rw [truthNumeral,hz]; simp [unpack_pack]

#print axioms primEvalBack
#print axioms primLeftBack
#print axioms primRightBack
end ParameterFreeReaders.Buchholz.ID.Candidates
