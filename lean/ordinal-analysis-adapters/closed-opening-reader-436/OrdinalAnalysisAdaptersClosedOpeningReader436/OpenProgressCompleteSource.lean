import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressCompleteness
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID
theorem Proof.initialValidGrade {B : Bank} {truth : Nat→List Nat→Bool}
    (q : Proof) (hi : q.initial) (hv : LogicalValid B truth q) :
    q.grade≤B.operators.length := by
  induction q with
  | ax | ind => exact Nat.zero_le _
  | least i F t => exact hv
  | conj A D x y ix iy =>
    exact max_le (ix hi.1 hv.1) (iy hi.2 hv.2)
  | R C x y ix iy =>
    exact max_le (ix hi.1 hv.2.1) (iy hi.2 hv.2.2)
  | disj A D r x ih | ex A t x ih => exact ih hi hv
  | all A x ih => exact ih hi hv.2.1
  | closure i t x ih => exact ih hi hv.2
  | _=>cases hi

namespace UniformInitial
noncomputable def toProgressSource
    {R : Nat→Nat→Prop} [IsWellOrder Nat R]
    {baseTruth : Nat→List Nat→Bool} {r p b : Nat} {B : Bank} (hB : B.scoped)
    (d : UniformInitial B (OpenProgress.thresholdTruth R baseTruth p)
      [OpenProgress.E r p,OpenProgress.P p (.num b) true]) :
    OpenProgress.UniformProgressSource R baseTruth r p b B := by
  let f : Nat→NTerm := fun _=>.num 0
  let q := d.subst 0 hB f
  have hClosed : q.raw.closed := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro n hn
    obtain ⟨k,hk,he⟩ := Proof.freeSubst d.raw f hn
    cases he
  have hc : (q.raw.sequent B).Sub [OpenProgress.E r p,OpenProgress.P p (.num b) true] := by
    have e : [OpenProgress.E r p,OpenProgress.P p (.num b) true].map (Formula.subst f)
        = [OpenProgress.E r p,OpenProgress.P p (.num b) true] := by
      simp only [List.map_cons,List.map_nil]
      congr
    intro a ha
    have hh := q.conclusion a ha
    rw [e] at hh
    exact hh
  exact ⟨q.raw,q.initial,hClosed,q.raw.initialValidGrade q.initial (q.valid 0),q.valid,hc⟩

/-- Exact ordinary proof existence from the uniform Henkin term model,
then the same raw proof (with no parameter-dependent terms) enters
the checked open-progress ordinal extraction theorem. -/
theorem progressFromModels {R : Nat→Nat→Prop} [IsWellOrder Nat R]
    {baseTruth : Nat→List Nat→Bool} {r p b : Nat} {B : Bank} (hB : B.scoped)
    (eq : Nat) (hEq : ∀ w x y,OpenProgress.thresholdTruth R baseTruth p w eq [x,y]=true ↔ x=y)
    (h : ∀ s : UniformHenkin.Seed B (OpenProgress.thresholdTruth R baseTruth p),
      s.Eval eq hEq (OpenProgress.E r p) (fun i=>s.mkTerm eq hEq (.var i)) ∨
      s.Eval eq hEq (OpenProgress.P p (.num b) true) (fun i=>s.mkTerm eq hEq (.var i))) :
    Nonempty (OpenProgress.UniformProgressSource R baseTruth r p b B) := by
  let Γ := [OpenProgress.E r p,OpenProgress.P p (.num b) true]
  have q : Nonempty (UniformInitial B (OpenProgress.thresholdTruth R baseTruth p) Γ) :=
    UniformHenkin.complete 0 hB eq hEq Γ (fun s=>by
      rcases h s with e|e
      · exact ⟨_,by simp [Γ],e⟩
      · exact ⟨_,by simp [Γ],e⟩)
  obtain ⟨q⟩:=q
  exact ⟨q.toProgressSource hB⟩

#print axioms toProgressSource
#print axioms progressFromModels
end UniformInitial
end ParameterFreeReaders.Buchholz.ID
