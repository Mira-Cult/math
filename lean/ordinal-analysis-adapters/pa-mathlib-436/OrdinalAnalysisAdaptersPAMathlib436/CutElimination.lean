import OrdinalAnalysisAdaptersPA436.ProofTheory
import OrdinalAnalysisAdaptersPAMathlib436.Notation

/-! The normed PA infinitary elimination theorem preserves a concrete
finite-tower bound when each finite cut-rank step is charged one
omega-exponentiation. This is an explicit rank-restricted theorem, not
a claim about the syntactic IΣ_n fragment. -/
namespace OrdinalAnalysisAdaptersPAMathlib436
open OrdinalAnalysis
open OrdinalAnalysisAdaptersPA436
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding BeeperPA.CutElim
open _root_.Ordinal
open scoped _root_.Ordinal

theorem iterOmegaPow_value (r : Nat) (a : E0) :
    (iterOmegaPow r a).val.value = (fun x : Ordinal.{0} => ω ^ x)^[r] a.val.value := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    simp only [iterOmegaPow,ih,Function.iterate_succ_apply,E0.omegaPow,RawE0.value,add_zero]

theorem iterOmegaPow_cut (r m : Nat) (a : E0)
    (ha : a.val.ltb (tower m)=true) :
    (iterOmegaPow r a).val.ltb (tower (m+r))=true := by
  induction r generalizing m a with
  | zero => exact ha
  | succ r ih =>
    have ha' : (E0.omegaPow a).val.ltb (tower (m+1))=true := by
      apply (RawE0.compare_cnf _ _ (E0.omegaPow a).property (tower_cnf (m+1))).2
      change ω ^ a.val.value + 0 < ω ^ (tower m).value + 0
      simp only [add_zero]
      exact (opow_lt_opow_iff_right one_lt_omega0).2
        ((RawE0.compare_cnf _ _ a.property (tower_cnf m)).1 ha)
    have h := ih (m+1) (E0.omegaPow a) ha'
    simpa only [iterOmegaPow,Nat.add_assoc,Nat.add_comm 1 r] using h

theorem cutRankPreservation (m r : Nat) {a : E0} {k : Nat} {Γ : List InfForm}
    (ha : a.val.ltb (tower m)=true) (hk : 2≤k) (hd : InfProof a r k Γ) :
    ∃ b : E0, b.val.ltb (tower (m+r))=true ∧ InfProof b 0 k Γ :=
  ⟨iterOmegaPow r a,iterOmegaPow_cut r m a ha,cut_elim r hk hd⟩

theorem boundedCutProofExistence (m r : Nat) :
    Capability.Derivation.ProofExistence InfinitaryClaim InfinitaryClaim
      (fun c => admittedInfinitary c ∧ c.cutRank=r ∧ c.height.val.ltb (tower m)=true)
      (fun c d => eliminated c d ∧ d.height.val.ltb (tower (m+r))=true) := by
  constructor
  intro c hc
  obtain ⟨d,hd⟩ := normedCutElimination.sound c hc.1
  refine ⟨d,hd,?_⟩
  rw [hd.1, hc.2.1]
  exact iterOmegaPow_cut r m c.height hc.2.2

#print axioms iterOmegaPow_value
#print axioms cutRankPreservation
#print axioms boundedCutProofExistence
end OrdinalAnalysisAdaptersPAMathlib436
