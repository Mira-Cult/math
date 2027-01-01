import GradedClockArithmetic.ClosedOpening.ConeForm
import GradedClockArithmetic.ModelWords

/-!
# Exact numerical cones in nonstandard arithmetic models

Search terms · common prefix | scan | residual suffix | next digit |
concatenation | first-order word induction

All inputs are arbitrary model numbers. The induction on the first
word quantifies over the second word and uses the literal scan of the
common-head program. This identifies the suffix as well as the prefix.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelPrefix
open Aperture.PRA Aperture.PRA.Packed Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open Aperture.Bridge Aperture.Code L2Logic.Arithmetized L2Logic.Arithmetized.Relation

variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {B : Nat → M → Prop}

private theorem skipped {a b : M} (e : a ≠ b) (u v : M) :
    at1 skip (pairN (consN a u) (consN b v)) = pairN (consN a u) (consN b v) := by
  unfold at1 skip
  simp only [Aperture.PRA.push, Fin.cases_zero, pra_eval, clock_model, eqvMiss _ _ e, consN, head]

private theorem exactStep (I : FullInduction B) (a w u : M)
    (ih : ∀ x, scan skip w x = pairN Z u ↔ cat w u = x) (x : M) :
    scan skip (consN a w) x = pairN Z u ↔ cat (consN a w) u = x := by
  rw [catPush I]
  have no : ∀ y, pairN (consN a w) y ≠ pairN Z u := by
    intro y h
    have same := congrArg F h
    rw [fstPair, fstPair] at same
    exact Equations.nz _ same
  rcases splitWord x with rfl | ⟨b,v,rfl⟩
  · rw [scan, runStable (skipStop _ _)]
    exact iff_of_false (no _) (Equations.nz _)
  by_cases h : a = b
  · subst b
    rw [scanPush skipProgress (skipEq a w v), ih]
    exact ⟨congrArg (consN a), fun d => by simpa only [tailCons] using congrArg tail d⟩
  · rw [scan, runStable (skipped h _ _)]
    exact iff_of_false (no _) (fun d => h (by simpa only [headCons] using congrArg head d))

private def matched {n : Nat} (w x : PR n) := two (iterate skip) w (pair w x)

private theorem matchedE {n : Nat} (w x : PR n) (ts : Fin n → M) :
    eval (matched w x) ts = scan skip (eval w ts) (eval x ts) := by
  rw [matched, twoE, pairE]
  rfl

theorem scanExact (I : FullInduction B) (w x u : M) :
    scan skip w x = pairN Z u ↔ cat w u = x := by
  let p : Relation 3 := eqF (matched (.proj 1) (.proj 0)) (pair (constant 0) (.proj 2))
  let q : Relation 3 := eqF (prCat (.proj 1) (.proj 2)) (.proj 0)
  let r : Relation 2 := .all (.and (.imp p q) (.imp q p))
  apply I.word r (Fin.cases u Fin.elim0)
    (p:=fun y => ∀ z, scan skip y z = pairN Z u ↔ cat y u = z) ?_ ?_
    (fun a y ih => exactStep I a y u ih) w x
  · intro y
    rw [show r = Relation.all (.and (.imp p q) (.imp q p)) from rfl, modelHolds]
    apply forall_congr' fun z => ?_
    rw [modelAnd, modelHolds, modelHolds]
    simp only [p, q, eqModel, matchedE, pairE, constE, prCatE, Equations.proj]
    exact ⟨fun d => ⟨d.1,d.2⟩, fun d => ⟨d.mp,d.mpr⟩⟩
  · intro z
    rw [scan, runZ, catZero]
    exact ⟨fun h => by simpa only [sndPair] using congrArg G h.symm,
      fun e => congrArg (pairN Z) e.symm⟩

private theorem prefixRead (w x : M) :
    at2 ConeForm.prefixPR w x = O ↔ F (scan skip w x) = Z := by
  unfold at2 ConeForm.prefixPR
  rw [chooseE, oneE, twoE, pairE, incE, Equations.proj, Equations.proj,
    Equations.zero]
  change Aperture.PRA.cond (F (scan skip w x)) O Z = O ↔ _
  by_cases h : F (scan skip w x) = Z
  · rw [h,condZ]
    exact iff_of_true rfl rfl
  · rw [condNZ h]
    exact iff_of_false zeroNot h

theorem prefixExact (I : FullInduction B) (w x : M) :
    at2 ConeForm.prefixPR w x = O ↔ ∃ u, cat w u = x := by
  rw [prefixRead]
  constructor
  · intro h
    exact ⟨G (scan skip w x), (scanExact I w x _).mp (by rw [← h,decodePair])⟩
  · rintro ⟨u,e⟩
    rw [(scanExact I w x u).mpr e,fstPair]

private theorem digitRead (w x i : M) :
    modelHolds B ConeForm.nextDigit (Fin.cases x (args2 i w)) ↔
      ∃ u, G (scan skip w x) = consN i u := by
  unfold ConeForm.nextDigit
  rw [modelHolds, chooseE, Equations.zero]
  simp only [pra_eval, clock_model]
  let t := G (scan skip w x)
  change Aperture.PRA.cond t Z (eqv (head t) i O Z) = O ↔ ∃ u, t = consN i u
  rcases splitWord t with e | ⟨a,r,e⟩
  · rw [e,condZ]
    exact iff_of_false zeroNot (by rintro ⟨u,h⟩; exact Equations.nz _ h.symm)
  · rw [e,condNZ (show consN a r ≠ Z from Equations.nz _),headCons]
    by_cases h : a = i
    · subst a
      rw [eqvHit _ _ rfl]
      exact iff_of_true rfl ⟨r,rfl⟩
    · rw [eqvMiss _ _ h]
      exact iff_of_false zeroNot (by
        rintro ⟨u,hu⟩
        exact h (by simpa only [headCons] using congrArg head hu))

theorem digitExact (I : FullInduction B) (w x i : M) (h : at2 ConeForm.prefixPR w x = O) :
    modelHolds B ConeForm.nextDigit (Fin.cases x (args2 i w)) ↔
      ∃ u, cat w (consN i u) = x := by
  rw [digitRead]
  apply exists_congr
  intro u
  rw [← scanExact I]
  constructor
  · intro e
    rw [← e, ← (prefixRead w x).mp h, decodePair]
  · intro e
    rw [e,sndPair]

/-- The next-digit test alone reads the second suffix even after a
mismatch. The prefix guard in the child predicate is essential. -/
theorem digitWithoutPrefix {a b : M} (ne : a ≠ b) (w x : M) :
    modelHolds B ConeForm.nextDigit (Fin.cases (consN b x) (args2 b (consN a w))) ∧
    at2 ConeForm.prefixPR (consN a w) (consN b x) ≠ O := by
  have stopped : scan skip (consN a w) (consN b x) = pairN (consN a w) (consN b x) :=
    runStable (skipped ne _ _) _
  rw [digitRead, ne_eq, prefixRead, stopped, sndPair, fstPair]
  exact ⟨⟨x,rfl⟩, Equations.nz _⟩

end Aperture.Graded.Port.Numerical.ModelPrefix
