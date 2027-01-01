import OrdinalAnalysisAdaptersPAClockReflection436.CNFFundDomination
import OrdinalAnalysisAdaptersPAClockReflection436.StackUniformRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def diagonalValue (n t:M):M:=G (at2 runPR t n)
def diagonalRank (n t:M):M:=rankM (at2 runPR t n)
def diagonalIndex (n t:M):M:=diagonalValue n t⊖ₚn
theorem diagonalValueZero (n:M):diagonalValue n Z=n := by
  unfold diagonalValue;rw [runModelZero,startModel,sndPair]
theorem diagonalValueCases (n t:M):
    diagonalValue n (S t)=diagonalValue n t∨diagonalValue n (S t)=S (diagonalValue n t) := by
  unfold diagonalValue;rw [runModelSucc]
  by_cases e:F (at2 runPR t n)=Z
  · exact .inl (by rw [moveEmptyModel _ e])
  · rw [hardyValueStep _ e]
    split <;> simp
theorem diagonalValueGe (n t:M):n≤ₚdiagonalValue n t := by
  apply Model.induction (fun t=>n≤ₚdiagonalValue n t) (by unfold diagonalValue;pra_matrix)
  · rw [diagonalValueZero];exact leR _
  · intro i ih
    rcases diagonalValueCases n i with h|h
    · rwa [h]
    · rw [h];exact leTrans ih (leStep _)
theorem diagonalIndexZero (n:M):diagonalIndex n Z=Z := by
  unfold diagonalIndex;rw [diagonalValueZero,subSelf]
theorem indexValue (n t:M):n⊕ₚdiagonalIndex n t=diagonalValue n t :=
  invSub _ _ (diagonalValueGe _ _)
theorem indexSame (n t:M)(h:diagonalValue n (S t)=diagonalValue n t):
    diagonalIndex n (S t)=diagonalIndex n t := by unfold diagonalIndex;rw [h]
theorem indexSucc (n t:M)(h:diagonalValue n (S t)=S (diagonalValue n t)):
    diagonalIndex n (S t)=S (diagonalIndex n t) := by
  calc
    diagonalIndex n (S t)=S (diagonalValue n t)⊖ₚn:=by unfold diagonalIndex;rw [h]
    _=S (n⊕ₚdiagonalIndex n t)⊖ₚn:=by rw [indexValue]
    _=S (diagonalIndex n t):=by rw [←addS,cancelLeft]
theorem diagonalRankValid (n t:M):validM (diagonalRank n t)=O :=
  ((domainCheckIff _ _).mp (runRankDomainD n t)).1
theorem rankNonzeroToStack (s:M)(h:rankM s≠Z):F s≠Z := by
  intro z;apply h
  rw [rankExact,z,reverseZero]
/-- Finite controlled descent can be longer than no terminal diagonal
Hardy trace. Every hypothesis is on literal primitive-recursive codes;
none presupposes well-foundedness or a total fast-growing evaluator. -/
theorem controlledTraceBound (path:PR 2)(q n t:M)(halt:at2 remainingPR n t=Z)
    (initial:lessM (at2 path Z q) (diagonalRank n Z)=O)
    (guard:∀ i:M,i≤ₚdiagonalIndex n t→validM (at2 path i q)=O∧normM (at2 path i q)≤ₚn⊕ₚi)
    (descending:∀ i:M,i<ₚdiagonalIndex n t→lessM (at2 path (S i) q) (at2 path i q)=O) :False := by
  let k:=diagonalIndex n t
  have inv:∀ j:M,diagonalIndex n j≤ₚk→lessM (at2 path (diagonalIndex n j) q) (diagonalRank n j)=O := by
    apply Model.induction (fun j=>diagonalIndex n j≤ₚk→lessM (at2 path (diagonalIndex n j) q) (diagonalRank n j)=O)
      (by unfold diagonalIndex diagonalValue diagonalRank rankM lessM;pra_matrix)
    · intro _
      rw [diagonalIndexZero];exact initial
    · intro j ih hj
      let s:=at2 runPR j n
      have stepRank:diagonalRank n (S j)=rankM (at1 movePR s):=by unfold diagonalRank;rw [runModelSucc]
      have idxLe:diagonalIndex n j≤ₚk := by
        rcases diagonalValueCases n j with h|h
        · rwa [indexSame n j h] at hj
        · rw [indexSucc n j h] at hj
          exact leTrans (leStep _) hj
      have prev:=ih idxLe
      have nz:rankM s≠Z:=by
        intro z
        change lessM (at2 path (diagonalIndex n j) q) (rankM s)=O at prev
        rw [z,lessZeroRight] at prev
        exact Equations.nz _ prev.symm
      have hs:=rankNonzeroToStack s nz
      have hguard:=guard (diagonalIndex n j) idxLe
      have ctl:normM (at2 path (diagonalIndex n j) q)≤ₚG s:=by rw [indexValue n j] at hguard;exact hguard.2
      have sub:=fundBound (rankM s) (at2 path (diagonalIndex n j) q) (G s) (diagonalRankValid n j) hguard.1 prev ctl
      rw [stepRank,hardyRankStep s hs]
      by_cases hlim:succM (rankM s) (G s)=Z
      · have hv:diagonalValue n (S j)=diagonalValue n j:=by unfold diagonalValue;rw [runModelSucc,hardyValueStep _ hs,ite_eq_left hlim]
        rw [indexSame n j hv]
        rcases sub with h|⟨e,_⟩
        · exact h
        · rw [hlim] at e;exact False.elim (Equations.nz _ e.symm)
      · have hv:diagonalValue n (S j)=S (diagonalValue n j):=by unfold diagonalValue;rw [runModelSucc,hardyValueStep _ hs,ite_eq_right hlim]
        have ik:diagonalIndex n j<ₚk:=by rw [indexSucc n j hv] at hj;exact hj
        have dd:=descending _ ik
        rw [indexSucc n j hv]
        rcases sub with h|⟨_,e⟩
        · exact lessTrans _ _ _ dd h
        · rwa [←e]
  have h:=inv t (leR _)
  rw [remainingModel] at halt
  change lessM _ (rankM (at2 runPR t n))=O at h
  rw [rankExact,halt] at h
  change lessM _ (reverseM Z)=O at h
  rw [reverseZero,lessZeroRight] at h
  exact Equations.nz _ h.symm
#print axioms controlledTraceBound
end Aperture.PRA.LiteralDiagonal.Model
