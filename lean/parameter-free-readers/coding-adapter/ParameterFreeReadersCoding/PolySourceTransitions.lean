import ParameterFreeReadersCoding.GuardedGraphTransport
import ParameterFreeReadersCoding.AppSourceTransitions
import ParameterFreeReadersCoding.PolyRawClauses
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol)
variable {B : Bank}

def polyValuePR : PR 2 := mk 2 [.proj 0,.proj 1]
def openFramePR : PR 1 := mk 3 [.proj 0]

theorem polyValueGuardExact (history : PR 2) (p : PR 3) (t : Nat) (e v : NTerm) (ρ : Nat→Nat) :
    (graphGuard polyValuePR [.num t,e] v).holds (runtimeTruth history p) ρ ↔ v.eval ρ=pack [2,t,e.eval ρ] := by
  unfold graphGuard Guard.holds
  change runtimeTruth history p (graphSymbol polyValuePR) [v.eval ρ,t,e.eval ρ]=true ↔ _
  rw [runtimeParity history p polyValuePR _ _ rfl]
  rw [polyValuePR,mkEval]; rfl

theorem openFrameGuardExact (history : PR 2) (p : PR 3) (k q : NTerm) (ρ : Nat→Nat) :
    (graphGuard openFramePR [k] q).holds (runtimeTruth history p) ρ ↔ q.eval ρ=pack [3,k.eval ρ] := by
  unfold graphGuard Guard.holds
  change runtimeTruth history p (graphSymbol openFramePR) [q.eval ρ,k.eval ρ]=true ↔ _
  rw [runtimeParity history p openFramePR _ _ rfl]
  rw [openFramePR,mkEval]; rfl

def genEvalBack (history : PR 2) (p : PR 3) (i t : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (e k v : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(retOK (codedRuntimeSymbols i) v k).neg,evalOK (codedRuntimeSymbols i) (.num (pack [4,t])) e k,
       (graphAtom polyValuePR [.num t,e] v).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 7 [v,k]).neg::graphOK i 11 [.num (pack [4,t]),e,k]::[graphGuard polyValuePR [.num t,e] v].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 7 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hv := (polyValueGuardExact history p t e v env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 11 [pack [4,t],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 7 [v.eval env,k.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,genEvalRaw] at h2
  apply (truthRet _ _ _ _ _).mpr
  rw [hv]
  split at h2 <;> omega

def specEvalBack (history : PR 2) (p : PR 3) (i t : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num t) e q).neg,evalOK (codedRuntimeSymbols i) (.num (pack [5,t])) e k,
       (graphAtom openFramePR [k] q).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num t,e,q]).neg::graphOK i 11 [.num (pack [5,t]),e,k]::[graphGuard openFramePR [k] q].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (openFrameGuardExact history p k q env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 11 [pack [5,t],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 11 [t,e.eval env,q.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,specEvalRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hq]
  split at h2 <;> omega

theorem truthOpen (history : PR 2) (p : PR 3) (v k c : Nat) :
    runtimeTruth history p 13 [v,k,c]=true↔c=pack [0,((unpack v)[1]?).getD 0,((unpack v)[2]?).getD 0,k] := by
  rw [show 13=2*6+1 by decide,runtimeTruthOdd]
  simp [runtimeExtra]

def openReturnBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (v k q : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(openOK (codedRuntimeSymbols i) v k).neg,retOK (codedRuntimeSymbols i) v q,
       (graphAtom openFramePR [k] q).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 13 [v,k]).neg::graphOK i 7 [v,q]::[graphGuard openFramePR [k] q].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 13 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (openFrameGuardExact history p k q env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 7 [v.eval env,q.eval env,c]=true at h1
  change runtimeTruth history p 13 [v.eval env,k.eval env,d]=true
  rw [truthRet,hq] at h1
  rw [truthStep,h1,openReturnRaw] at h2
  apply (truthOpen _ _ _ _ _).mpr
  split at h2 <;> omega

/-- Under the exact poly closure graph, opening its body is simply the
actual evaluation configuration with its original environment. -/
def polyOpenTransport (history : PR 2) (p : PR 3) (i t : Nat) (e v k : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num t) e k).neg,openOK (codedRuntimeSymbols i) v k,
       (graphAtom polyValuePR [.num t,e] v).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num t,e,k]).neg::graphOK i 13 [v,k]::[graphGuard polyValuePR [.num t,e] v].map Guard.falseLit)
  apply graphTransportGuarded i 13 11 _ _ _
  intro env c hg h1
  have hv := (polyValueGuardExact history p t e v env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 13 [v.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 11 [t,e.eval env,k.eval env,c]=true
  rw [truthOpen,hv,unpack_pack] at h1
  exact (truthEval _ _ _ _ _ _).mpr h1

def polyShapeClause (history : PR 2) (p : PR 3) (t : Nat) (e v : NTerm) :
    StandardProof B (runtimeTruth history p) [.arith 5 [v] true,(graphAtom polyValuePR [.num t,e] v).neg] := by
  apply StandardProof.arithmeticClause
  · intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl <;> trivial
  · intro env
    cases hg : runtimeTruth history p (graphSymbol polyValuePR) [v.eval env,t,e.eval env]
    · exact ⟨graphSymbol polyValuePR,[v,.num t,e],false,by simp [graphAtom,Formula.neg],hg⟩
    · have hv := (polyValueGuardExact history p t e v env).mp hg
      refine ⟨5,[v],true,by simp,?_⟩
      change runtimeTruth history p 5 [v.eval env]=true
      rw [show 5=2*2+1 by decide,runtimeTruthOdd]
      simp [runtimeExtra,hv,unpack_pack]

#print axioms genEvalBack
#print axioms specEvalBack
#print axioms openReturnBack
#print axioms polyOpenTransport
end ParameterFreeReaders.Buchholz.ID.Candidates
