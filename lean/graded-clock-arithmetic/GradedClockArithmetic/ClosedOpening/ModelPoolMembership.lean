import GradedClockArithmetic.ClosedOpening.ModelClosureCertificate
import GradedClockArithmetic.ClosedOpening.ModelCertificateJoinCore

/-! The literal capture checker reads exactly a finite list of
membership tests at stored-fold slots. Dead slots still consume a
number; all other entries are rejected. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.FoldModel
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M] {B : Nat → M → Prop}

def PoolMatches (age prior : M) : List Entry → M → Prop
  | [], w => w = Z
  | .dead :: es, w => ∃ x t, w = consN x t ∧ PoolMatches age prior es t
  | .val (.fold b) :: es, w => ∃ x t, w = consN x t ∧
      at2 Fold.memPR (row b age x) prior = O ∧ PoolMatches age prior es t
  | _ :: _, _ => False

theorem poolCheckExact (age prior xs : E) (es : List Entry) (s : Fin 1 → M) :
    eval (poolCheck age prior es xs) s = O ↔
      PoolMatches (eval age s) (eval prior s) es (eval xs s) := by
  induction es generalizing xs with
  | nil =>
    rw [poolCheck,chooseE,constE,constE]
    change cond (eval xs s) O Z = O ↔ eval xs s = Z
    by_cases e : eval xs s = Z
    · rw [e,condZ]
      simp
    · rw [condNZ e]
      exact iff_of_false (fun h => Equations.nz _ h.symm) e
  | cons e es ih =>
    rcases splitWord (eval xs s) with h|⟨x,t,h⟩
    · cases e with
      | dead =>
        rw [poolCheck,chooseE,h,condZ,constE,PoolMatches]
        exact iff_of_false (fun e => Equations.nz _ e.symm)
          (by rintro ⟨_,_,e,_⟩; exact Equations.nz _ e.symm)
      | port =>
        simp only [poolCheck,constE,PoolMatches]
        exact iff_of_false (fun e => Equations.nz _ e.symm) (fun e => e)
      | val a =>
        cases a <;> simp only [poolCheck,chooseE,h,condZ,constE,PoolMatches]
        all_goals first
        | exact iff_of_false (fun e => Equations.nz _ e.symm) (fun e => e)
        | exact iff_of_false (fun e => Equations.nz _ e.symm)
            (by rintro ⟨_,_,e,_,_⟩; exact Equations.nz _ e.symm)
    · have ht : eval (tl xs) s = t := by rw [tailE,h,tailCons]
      have hh : eval (hd xs) s = x := by rw [headE,h,headCons]
      have unique {a b : M} (e : consN x t = consN a b) : x = a ∧ t = b :=
        ⟨by simpa only [headCons] using congrArg head e,
          by simpa only [tailCons] using congrArg tail e⟩
      cases e with
      | dead =>
        rw [poolCheck,chooseE,h,condNZ (show consN x t ≠ Z from Equations.nz _),ih,ht,PoolMatches]
        constructor
        · intro e; exact ⟨x,t,rfl,e⟩
        · rintro ⟨a,b,e,g⟩
          obtain ⟨rfl,rfl⟩ := unique e
          exact g
      | port =>
        simp only [poolCheck,constE,PoolMatches]
        exact iff_of_false (fun e => Equations.nz _ e.symm) (fun e => e)
      | val a =>
        cases a with
        | fold b =>
          rw [poolCheck,chooseE,h,condNZ (show consN x t ≠ Z from Equations.nz _),
            eqvE,twoE,pairE,pairE,constE,hh,constE,constE]
          change eqv (at2 Fold.memPR (row b (eval age s) x) (eval prior s)) O
            (eval (poolCheck age prior es (tl xs)) s) Z = O ↔ _
          rw [eqvOneAnd,ih,ht,PoolMatches]
          constructor
          · rintro ⟨u,v⟩; exact ⟨x,t,rfl,u,v⟩
          · rintro ⟨a,b,e,u,v⟩
            obtain ⟨rfl,rfl⟩ := unique e
            exact ⟨u,v⟩
        | _ =>
          simp only [poolCheck,constE,PoolMatches]
          exact iff_of_false (fun e => Equations.nz _ e.symm) (fun e => e)

omit [Model M] in
theorem poolMonotone {age old new : M} (inc : ∀ p, at2 Fold.memPR p old = O → at2 Fold.memPR p new = O)
    {es : List Entry} {w : M} (h : PoolMatches age old es w) :
    PoolMatches age new es w := by
  induction es generalizing w with
  | nil => exact h
  | cons e es ih =>
    cases e with
    | dead =>
      obtain ⟨x,t,rfl,g⟩ := h
      exact ⟨x,t,rfl,ih g⟩
    | port => exact False.elim h
    | val a =>
      cases a with
      | fold b =>
        obtain ⟨x,t,rfl,h,g⟩ := h
        exact ⟨x,t,rfl,inc _ h,ih g⟩
      | _ => exact False.elim h

#print axioms poolCheckExact
#print axioms poolMonotone
end Aperture.Graded.Port.Numerical.FoldModel
