import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceSides
import OriginalSeedRecoder.Transport.SourceAtomNorm
import OriginalSeedRecoder.Transport.PortCongrAtom

/-! Substitution hits exactly the selected set slot. A missed slot in
    the same sort still drops by one when it lay above the removed slot;
    its two views agree, but need not equal the original term. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss ltLit)
open BoolCode (both either)
namespace Relay
open Checker (bin normT normN normF dataN pairEq FormData formShape termSub)
variable {M : Type} [Ops M] [Model M]
variable {s i j k e d a b x y t c n f r l u w h v D g : M}

open View (interp tm Normal mem equal)
def pointAt (e s i j x : M) := tm e (termSub (S s) i (pairN (S s) j) x)
declare_model_quote qPointAt for pointAt [e, s, i, j, x] at z unfolding [pointAt, termSub]

theorem pointNormal (h : Normal e) (s i j x : M) :
    machine.normal (G (pointAt e s i j x)) := View.nTm h _

theorem colNormal (h : Normal e) (s j : M) : machine.normal (G (col e s j)) :=
  View.nLookup h ..

theorem chooseIff (s i x : M) : chosenN (S s) i x ≠ Z ↔ F x = S s ∧ G x = i := by
  by_cases h : F x = S s
  · rw [chosenN,h,condS,eqvHit _ _ rfl]
    by_cases a : G x = i
    · rw [eqvHit _ _ a.symm];exact ⟨fun _ => ⟨rfl,a⟩,fun _ => Equations.nz _⟩
    rw [eqvMiss _ _ (Ne.symm a)]
    exact ⟨fun b => (b rfl).elim,fun b => (a b.2).elim⟩
  · rw [chosenN,eqvMiss _ _ (Ne.symm h)]
    rcases Checker.peel (F x) with hx|⟨v,hx⟩
    · rw [hx,condZ];exact ⟨fun b => (b rfl).elim,fun b => (h (hx.trans b.1)).elim⟩
    · rw [hx,condS];exact ⟨fun b => (b rfl).elim,fun b => (h (hx.trans b.1)).elim⟩

theorem touched (h : chosenN (S s) i x ≠ Z) (e j : M) :
    F x = S s ∧ pointAt e s i j x = col e s j := by
  obtain ⟨t,a⟩ := (chooseIff ..).mp h
  exact ⟨t,by rw [pointAt,←pair_decode x,t,a,View.termSlot,View.tmSet];rfl⟩

theorem other (h : F x ≠ S s) (e i j : M) : pointAt e s i j x = tm e x := by
  rw [pointAt,←pair_decode x]
  rcases Checker.peel (F x) with hx|⟨t,hx⟩
  · rw [hx,View.termNumber]
  · have p : s ≠ t := fun b => h (hx.trans (congrArg S b.symm))
    rw [hx,View.termFixed p]

theorem neutral (h : chosenN (S s) i x = Z) (e j k : M) :
    pointAt e s i j x = pointAt e s i k x := by
  by_cases hx : F x = S s
  · have w : G x ≠ i := fun d => (chooseIff ..).mpr ⟨hx,d⟩ h
    rw [pointAt,pointAt,←pair_decode x,hx,View.termAt w,View.termAt w]
  · rw [other hx,other hx]

theorem sideEq (e s i j t x y : M) :
    side e s i j (bin 1 t (pairN x y)) = equal t (pointAt e s i j x) (pointAt e s i j y) := by
  rw [side,bin,Checker.subAtomM (ltLit (show 1 < 3 by decide)) (Equations.nz _)]
  exact View.interpEq ..
theorem sideMem (e s i j t x y : M) :
    side e s i j (bin 2 t (pairN x y)) = mem t (pointAt e s i j x) (pointAt e s i j y) := by
  rw [side,bin,Checker.subAtomM (ltLit (show 2 < 3 by decide)) (Equations.nz _)]
  exact View.interpMem ..

#print axioms touched
#print axioms neutral
#print axioms sideMem
end Relay
end Aperture.PRA.Finite.Expr.Plain
