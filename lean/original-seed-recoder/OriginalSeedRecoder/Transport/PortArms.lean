import OriginalSeedRecoder.Transport.PortJourney

/-! Each finite dispatch, including the default for nonstandard formulas. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open Exec (eqvE less lessE small large ltLit)
namespace JourneyLaw
variable (J : Journey)

def Arm (t : M) (n : Nat) := (t = lit n ∧ n ≤ 8) ∨ (lit 8 <ₚ t ∧ n = 0)

theorem pastMenu (f : Nat → E) (x : E) (i : M) {n : Nat}
    (h : lit n <ₚ at1 x i) :
    at1 (Walk.menu x f n) i = at1 (f 0) i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold at1
    rw [Walk.menu,eqvE,constE]
    change Exec.eqv (at1 x i) _ _ _ = _
    rw [eqvMiss _ _ (ltNe h).symm]
    exact ih (leTrans (leStep _) h)

theorem pickedJ (f : Nat → E) (x : E) (i : M) {n : Nat}
    (h : Arm (at1 x i) n) :
    at1 (Walk.menu x f 8) i = at1 (f n) i := by
  rcases h with ⟨a,b⟩|⟨a,rfl⟩
  · exact menuAt _ _ _ a b
  · exact pastMenu _ _ _ a

omit [Model M] in
theorem low {k : Nat} (h : k ≤ 8) : Arm (lit k : M) k := .inl ⟨rfl,h⟩
omit [Model M] in
theorem high {t : M} (h : lit 8 <ₚ t) : Arm t 0 := .inr ⟨h,rfl⟩

theorem atomArm {t : M} {k : Nat} (h : Arm t k) (d p : M) :
    at1 (atomJ J) (pairN (pairN t d) p) =
    at1 (J.atom k (right (left arg)) (right arg)) (pairN (pairN t d) p) := by
  apply pickedJ (fun r => J.atom r (right (left arg)) (right arg)) (left (left arg))
  simp only [at1,pra_eval]; exact h

theorem firstArm {t : M} {k : Nat} (h : Arm t k) (d p : M) :
    at1 (firstJ J) (pairN (pairN t d) p) =
    at1 (J.first k (right (left arg)) (right arg)) (pairN (pairN t d) p) := by
  apply pickedJ (fun r => J.first r (right (left arg)) (right arg)) (left (left arg))
  simp only [at1,pra_eval]; exact h

theorem secondArm {t : M} {k : Nat} (h : Arm t k) (d p w : M) :
    at1 (secondJ J) (half (pairN (pairN t d) p) w) =
    at1 (J.second k (right (left (right (left arg)))) (right (right (left arg))) (right arg)) (half (pairN (pairN t d) p) w) := by
  apply pickedJ (fun r => J.second r (right (left (right (left arg)))) (right (right (left arg))) (right arg)) (left (left (right (left arg))))
  simp only [at1,half,firstRet,pra_eval]; exact h

theorem singleArm {t : M} {k : Nat} (h : Arm t k) (d p w : M) :
    at1 (singleJ J) (half (pairN (pairN t d) p) w) =
    at1 (J.finish k (right (left (right (left arg)))) (right (right (left arg))) (right arg) (constant 0)) (half (pairN (pairN t d) p) w) := by
  apply pickedJ (fun r => J.finish r (right (left (right (left arg)))) (right (right (left arg))) (right arg) (constant 0)) (left (left (right (left arg))))
  simp only [at1,half,firstRet,pra_eval]; exact h

theorem doubleArm {t : M} {k : Nat} (h : Arm t k) (d p w y : M) :
    at1 (doubleJ J) (full (pairN (pairN t d) p) w y) =
    at1 (J.finish k (right (left (left (right (left arg))))) (right (left (right (left arg)))) (right (right (left arg))) (right arg)) (full (pairN (pairN t d) p) w y) := by
  apply pickedJ (fun r => J.finish r (right (left (left (right (left arg))))) (right (left (right (left arg)))) (right (right (left arg))) (right arg)) (left (left (left (right (left arg)))))
  simp only [at1,full,lastRet,pra_eval]; exact h

end JourneyLaw
end Aperture.PRA.Finite.Expr.Plain
