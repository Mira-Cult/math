import OriginalSeedRecoder.Transport.ReviewCanonNum
import OriginalSeedRecoder.Transport.ReviewChange

/-! Exact shape of fixed points of the formula canonicalizer in arbitrary
    PRA models. Tags are ordinary bounded constructor names, not model indices. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (leOrLt ltLit)

def FormData (j : Nat) (d : M) :=
  match j with
  | 0 => Z
  | 1 | 2 => pairN (F d) (pairN (normT (F (G d))) (normT (G (G d))))
  | 3 => normF d
  | 4 | 5 | 6 => pairN (normF (F d)) (normF (G d))
  | _ => pairN (F d) (normF (G d))

def armParts (j : Nat) (d a b c : M) :=
  match j with
  | 0 => Z
  | 1 | 2 => pairN (F d) (pairN (normT (F (G d))) (normT (G (G d))))
  | 3 => a
  | 4 | 5 | 6 => pairN b c
  | _ => pairN (F d) c

theorem formArm (j : Nat) (b : j ≤ 8) (m : M) :
    at1 (Q.fmArm j) m = pairN (lit j) (armParts j (at1 rawArg m)
      (at1 (Q.backAt rawArg) m) (at1 (Q.backAt rawU) m) (at1 (Q.backAt rawV) m)) := by
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Q.fmArm,at1,constE]
    exact zeroPair.symm
  all_goals
    simp only [Q.fmArm,at1,armParts,rawArg,rawU,rawV,pairE,leftN,rightN,constE,termE]

theorem formDispatch (t d : M) :
    ∃ j : Nat, j ≤ 8 ∧ normF (pairN t d) = at1 (Q.fmArm j) (frame Q.fmStep (pairN t d)) := by
  rw [normF,Q.normForm,current]
  rcases leOrLt t (lit 7) with h|h
  · obtain ⟨j,b,rfl⟩ := bounded h
    exact ⟨j,by omega,picked (x:=tagP) (n:=7) (f:=Q.fmArm) (b:=Q.fmArm 8) (rawTag ..) b⟩
  · exact ⟨8,by decide,missed (x:=tagP) (n:=7) (f:=Q.fmArm) (b:=Q.fmArm 8)
      (by rw [rawTag];exact h)⟩

theorem formTag (t d : M) (h : normF (pairN t d) = pairN t d) :
    ∃ j : Nat, j ≤ 8 ∧ t = lit j := by
  obtain ⟨j,b,w⟩ := formDispatch t d
  rw [w,formArm _ b,pairEq] at h
  exact ⟨j,b,h.1.symm⟩

omit [Model M] in
theorem formParts (i : Nat) (b : i ≤ 7) (d : M) :
    armParts (i+1) d (normF d) (normF (F d)) (normF (G d)) = FormData (i+1) d := by
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem fmSelect {j : Nat} (b : j ≤ 8) {m : M} (e : at1 tagP m = lit j) :
    at1 Q.fmStep m = at1 (Q.fmArm j) m := by
  change at1 (Q.select tagP 7 Q.fmArm (Q.fmArm 8)) m = _
  by_cases u : j ≤ 7
  · exact picked e u
  · have v : j = 8 := by omega
    subst j
    exact missed (by rw [e];exact ltLit (by decide))

omit [Model M] in
theorem fmParts {j : Nat} (b : j ≤ 8) (d e x y z : M) (raw : e = d)
    (a : j ≠ 0 → x = normF d)
    (l : j ≠ 0 → y = normF (F d))
    (r : j ≠ 0 → z = normF (G d)) :
    armParts j e x y z = FormData j d := by
  cases j with
  | zero => rfl
  | succ i =>
    specialize a (Nat.succ_ne_zero i)
    specialize l (Nat.succ_ne_zero i)
    specialize r (Nat.succ_ne_zero i)
    subst e x y z
    exact formParts i (by omega) d

theorem fmFields {j : Nat} (b : j ≤ 8) (d : M)
    {m : M} (raw : at1 rawArg m = d)
    (a : j ≠ 0 → at1 (Q.backAt rawArg) m = normF d)
    (l : j ≠ 0 → at1 (Q.backAt rawU) m = normF (F d))
    (r : j ≠ 0 → at1 (Q.backAt rawV) m = normF (G d)) :
    at1 (Q.fmArm j) m = pairN (lit j) (FormData j d) := by
  exact (formArm j b m).trans
    (congrArg (pairN _) (fmParts b d _ _ _ _ raw a l r))

theorem formShape {j : Nat} (b : j ≤ 8) (d : M) :
    normF (pairN (lit j) d) = pairN (lit j) (FormData j d) := by
  exact (current Q.fmStep _).trans ((fmSelect b (rawTag ..)).trans
    (fmFields b d (rawData ..)
      (fun h => backData _ (rootPositive (by omega)) _)
      (fun h => backFirst _ (rootPositive (by omega)) _)
      (fun h => backSecond _ (rootPositive (by omega)) _)))

theorem formCanonical (t d : M) :
    normF (pairN t d) = pairN t d ↔ ∃ j : Nat, j ≤ 8 ∧ t = lit j ∧ FormData j d = d := by
  constructor
  · intro h
    obtain ⟨j,b,rfl⟩ := formTag _ _ h
    rw [formShape b,pairEq] at h
    exact ⟨j,b,rfl,h.2⟩
  · rintro ⟨j,b,rfl,k⟩;rw [formShape b,k]
#print axioms formCanonical
end Aperture.PRA.Finite.Checker
