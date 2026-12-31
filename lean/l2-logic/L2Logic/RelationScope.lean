import PALogic.PRScope
import L2Logic.ArithmeticRelations
import L2Logic.PAEmbedding
import L2Logic.StrongInduction

/-! Exact free numerical scope of the arithmetized relation compiler.
Permits safe contextual induction and generalization of its literal output. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge

theorem compile_numScope {n : Nat} (r : Relation n) :
    ∀ ts v, v∈(r.compile ts).freeNumVars → ∃ i, v∈(ts i).vars := by
  induction r with
  | check p =>
    intro ts v h
    rw [compile,L2Logic.ofPA_freeNumVars] at h
    rcases compile_scope p ts (.num 1) v h with h|h
    · simp [Term.num,Term.vars] at h
    · exact h
  | mem X p =>
    intro ts v h
    simp only [compile,L2.Form.ex0,L2.Form.and,L2.Form.freeNumVars,List.mem_filter,
      List.mem_append,L2Logic.ofPA_freeNumVars,bne_iff_ne,Term.vars,List.mem_cons,List.not_mem_nil,or_false] at h
    obtain ⟨h,hne⟩:=h
    rcases h with h|h
    · rcases compile_scope p ts (.var (bound ts .zero)) v h with h|h
      · simp [Term.vars] at h; contradiction
      · exact h
    · contradiction
  | imp p q ih jh=>
    intro ts v h
    simp only [compile,L2.Form.freeNumVars,List.mem_append] at h
    exact h.elim (ih ts v) (jh ts v)
  | neg p ih=>exact ih
  | all p ih=>
    intro ts v h
    simp only [compile,L2.Form.freeNumVars,List.mem_filter,bne_iff_ne] at h
    obtain ⟨h,hne⟩:=h
    obtain ⟨i,hi⟩:=ih (Fin.cases (.var (bound ts .zero)) ts) v h
    revert hi
    refine Fin.cases ?_ (fun j=>?_) i
    · intro h; simp [Term.vars] at h; contradiction
    · intro h; exact ⟨j,h⟩

theorem closedNumerical {r : Relation 0} : (r.compile Fin.elim0).freeNumVars=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v h
  obtain ⟨i,_⟩:=compile_numScope r Fin.elim0 v h
  exact Fin.elim0 i

theorem compile_substFresh {n : Nat} (r : Relation n) (ts : Fin n→Term)
    (x : Nat) (s : Term) (fresh : ∀ i,x∉(ts i).vars) :
    (r.compile ts).subst0 x s=r.compile ts :=
  L2Logic.ACA0.Context.substNumFresh _ _ _ (by
    intro h; obtain ⟨i,h⟩:=compile_numScope r ts x h; exact fresh i h)

#print axioms compile_numScope
#print axioms closedNumerical
#print axioms compile_substFresh
end L2Logic.Arithmetized.Relation
