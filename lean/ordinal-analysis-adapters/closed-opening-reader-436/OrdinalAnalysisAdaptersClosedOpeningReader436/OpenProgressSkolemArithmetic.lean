import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemSyntax
import PRALogic.ModelAutomation.PackedRows
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M] {n : Nat}

theorem oneZero : (Aperture.PRA.O : M) ≠ Z := Equations.nz _

theorem conjunctionRead (ps : List (PR n)) (xs : Fin n→M) :
    Aperture.PRA.eval (conjunctionPR ps) xs=Aperture.PRA.O ↔ ∀ p∈ps,Aperture.PRA.eval p xs≠Z := by
  induction ps with
  | nil=>simp [conjunctionPR,incE,Equations.zero,Aperture.PRA.O]
  | cons p ps ih =>
    rw [conjunctionPR,chooseE,Equations.zero]
    by_cases hp : Aperture.PRA.eval p xs=Z
    · rw [hp,condZ]
      exact ⟨fun h=>False.elim (oneZero (M:=M) h.symm),fun h=>False.elim ((h p (by simp)) hp)⟩
    · rw [condNZ hp,ih]
      simp [hp]

theorem eqPRRead (a b : PR n) (xs : Fin n→M) :
    Aperture.PRA.eval (eqPR a b) xs=Aperture.PRA.O ↔ Aperture.PRA.eval a xs=Aperture.PRA.eval b xs := by
  unfold eqPR
  rw [eqIfE']
  simp only [incE,Equations.zero,Aperture.PRA.O]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (Ne.symm (oneZero (M:=M))) (by assumption)

theorem lessPRRead (a b : PR n) (xs : Fin n→M) :
    Aperture.PRA.eval (lessPR a b) xs=Aperture.PRA.O ↔ Aperture.PRA.eval a xs<ₚeval b xs := by
  by_cases h : Aperture.PRA.eval a xs<ₚeval b xs
  · rw [lessPR,ltIfYes _ _ _ _ _ h,incE,Equations.zero]
    exact iff_of_true rfl h
  · rw [lessPR,ltIfNo _ _ _ _ _ ((leOrLt _ _).resolve_right h),Equations.zero]
    exact iff_of_false (Ne.symm (oneZero (M:=M))) h

theorem eqPRNonzero (a b : PR n) (xs : Fin n→M) :
    Aperture.PRA.eval (eqPR a b) xs≠Z ↔ Aperture.PRA.eval a xs=Aperture.PRA.eval b xs := by
  unfold eqPR
  rw [eqIfE']
  simp only [incE,Equations.zero]
  split <;> simp_all [Equations.nz]

theorem lessPRNonzero (a b : PR n) (xs : Fin n→M) :
    Aperture.PRA.eval (lessPR a b) xs≠Z ↔ Aperture.PRA.eval a xs<ₚeval b xs := by
  by_cases h : Aperture.PRA.eval a xs<ₚeval b xs
  · rw [lessPR,ltIfYes _ _ _ _ _ h,incE,Equations.zero]
    exact iff_of_true (Equations.nz _) h
  · rw [lessPR,ltIfNo _ _ _ _ _ ((leOrLt _ _).resolve_right h),Equations.zero]
    exact iff_of_false (fun hn=>hn rfl) h

theorem nodeEval (a b c : PR n) (xs : Fin n→M) :
    Aperture.PRA.eval (node a b c) xs=pairN (Aperture.PRA.eval a xs) (pairN (Aperture.PRA.eval b xs) (Aperture.PRA.eval c xs)) := by
  simp only [node,pairE]
theorem nodeTagEval (v : PR n) (xs : Fin n→M) :
    Aperture.PRA.eval (nodeTag v) xs=Aperture.PRA.Packed.F (Aperture.PRA.eval v xs) := by
  rw [nodeTag,oneE]
  rfl
theorem nodeParameterEval (v : PR n) (xs : Fin n→M) :
    Aperture.PRA.eval (nodeParameter v) xs=Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.eval v xs)) := by
  rw [nodeParameter,oneE,oneE]
  rfl
theorem nodeWordEval (v : PR n) (xs : Fin n→M) :
    Aperture.PRA.eval (nodeWord v) xs=Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.eval v xs)) := by
  rw [nodeWord,oneE,oneE]
  rfl
theorem rootEval (k : Nat) (z : M) :
    at1 (rootPR k) z=pairN (lit k) (pairN z Z) := by
  unfold at1 rootPR
  rw [nodeEval,constE,Equations.proj,Equations.zero]
  rfl

#print axioms conjunctionRead
#print axioms nodeEval
#print axioms rootEval
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
