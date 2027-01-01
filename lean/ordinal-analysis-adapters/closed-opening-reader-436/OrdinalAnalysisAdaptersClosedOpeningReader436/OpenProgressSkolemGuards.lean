import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemArithmetic
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
local notation "E" => Aperture.PRA.eval
local notation "N1" => Aperture.PRA.O

theorem bitDueRead (xs : Fin 2→M) :
    E bitDuePR xs=N1 ↔
    xs 0<ₚ E (len (.proj 1)) xs ∧ Aperture.PRA.Packed.F (xs 0)=Z := by
  rw [bitDuePR,conjunctionRead]
  simp [List.mem_cons,lessPRNonzero,eqPRNonzero,Equations.proj,Equations.zero,oneE,Packed.F]

theorem readyRead (i : Nat) (p : Prenex.Form) (xs : Fin 3→M) :
    E (readyPR i p) xs=N1 ↔
    let a := assignment p.quantifiers
    let b := E (len (.proj 0)) xs
    xs 1<ₚ b ∧ E (len (.proj 1)) xs=lit a.universals ∧
      (∀ j∈a.addresses,E j xs<ₚ b) ∧
      (∀ t∈oracleTerms i p.matrix,E (bitAddr (one (ND.envTermPR t) a.env)) xs<ₚ b) := by
  unfold readyPR
  rw [conjunctionRead]
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,or_imp,forall_and,forall_eq_or_imp,forall_eq,exists_imp,
    lessPRNonzero,eqPRNonzero,Equations.proj,constE]
  constructor
  · intro h
    refine ⟨h.1.1.1,h.1.1.2,?_,?_⟩
    · intro j hj
      exact (lessPRNonzero _ _ _).1 (h.1.2 _ j ⟨hj,rfl⟩)
    · intro t ht
      exact (lessPRNonzero _ _ _).1 (h.2 _ t ⟨ht,rfl⟩)
  · intro h
    refine ⟨⟨⟨h.1,h.2.1⟩,?_⟩,?_⟩
    · intro q j hj
      rw [←hj.2,lessPRNonzero]
      exact h.2.2.1 j hj.1
    · intro q t ht
      rw [←ht.2,lessPRNonzero]
      exact h.2.2.2 t ht.1

theorem childShapeRead (k : Nat) (xs : Fin 2→M) :
    E (childShapePR k) xs=N1 ↔
    Aperture.PRA.Packed.F (xs 0)=lit k ∧ Aperture.PRA.Packed.F (xs 1)=lit k ∧
    Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (xs 0))=Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (xs 1)) ∧
    Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (xs 0))=E (appendOne (nodeWord (.proj 1))
      (lookup (nodeWord (.proj 0)) (len (nodeWord (.proj 1))))) xs := by
  unfold childShapePR
  rw [conjunctionRead]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    eqPRNonzero,nodeTagEval,nodeParameterEval,Equations.proj,constE,nodeWordEval]

#print axioms bitDueRead
#print axioms readyRead
#print axioms childShapeRead
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
