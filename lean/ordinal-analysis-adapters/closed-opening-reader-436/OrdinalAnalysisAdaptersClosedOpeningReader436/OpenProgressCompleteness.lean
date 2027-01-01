import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressTermModel
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSchedule
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
noncomputable section
open Classical

theorem negMapNeg (Γ : Sequent) : (Γ.map Formula.neg).map Formula.neg=Γ := by
  rw [List.map_map]
  have e : Formula.neg ∘ Formula.neg=id := funext Formula.neg_neg
  rw [e,List.map_id]

/-- Actual finite ordinary uniform-source completeness reduction.
The countermodel is made from the consistency of the exact proof
calculus, rather than a new semantic derivability assumption. -/
theorem complete (v : V) (hB : B.scoped) (eq : Nat)
    (hEq : ∀ w x y,truth w eq [x,y]=true ↔ x=y) (Γ : Sequent)
    (h : ∀ s : Seed B truth,∃ A∈Γ,s.Eval eq hEq A
        (fun i=>s.mkTerm eq hEq (.var i))) :
    Nonempty (UniformInitial B truth Γ) := by
  apply Classical.byContradiction
  intro n
  have hC : Cons B truth (Γ.map Formula.neg) := by
    intro d
    rw [negMapNeg] at d
    exact n d
  let s : Seed B truth := ⟨Γ.map Formula.neg,hC,cofinalSchedule,cofinalScheduleCofinal,v,hB⟩
  obtain ⟨A,hA,hE⟩:=h s
  have hHas : s.Has A := by
    have q:=(s.evalRepresented eq hEq A (fun i=>s.mkTerm eq hEq (.var i)) NTerm.var (fun _=>rfl)).mp hE
    rwa [Formula.subst_var] at q
  have hNeg : s.Has A.neg := ⟨0,List.mem_map.mpr ⟨A,hA,rfl⟩⟩
  exact s.hasClash hHas hNeg

#print axioms complete
end
end ParameterFreeReaders.Buchholz.ID.UniformHenkin
