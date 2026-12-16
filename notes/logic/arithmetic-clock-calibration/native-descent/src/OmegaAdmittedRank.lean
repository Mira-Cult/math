import OmegaAdmitted
import PRDescentRank

/-! External calibration of the *valid-only* total numberings. All upper
    bounds are inclusions. Lower bounds use the existing stock embeddings
    at their computed widths, with no invalid padding and no launch roots.
    The stock cofinal maps are mathematical embeddings, not the primitive
    recursive proof-to-chain algorithms; those are in OmegaAdmitted. -/
namespace Aperture.Graded.PrimitiveDescent.Admitted
open Aperture.Bridge Aperture.Batch Aperture.Levels Aperture.Descent Aperture.Tree
open Aperture.Tier.Source
open Aperture.KB (pack Word)

def suborder (A : Order) (f h : Nat → Nat) (eq : ∀ x, h (f x) = x) : Order where
  lt y x := A.lt (f y) (f x)
  test y x := A.test (f y) (f x)
  irrefl x := A.irrefl (f x)
  trans := A.trans
  total y x := by
    rcases A.total (f y) (f x) with e | e
    · left; rw [← eq y,e,eq x]
    · exact Or.inr e
  wf := InvImage.wf f A.wf

noncomputable def fixedOrder (g : Nat) :=
  suborder (Widths.widths g) (clean g) (back g) (readClean g)

noncomputable def limitOrder :=
  suborder Wide.literalOrder across returnCode returnAcross

theorem fixedDecides (g : Nat) : Represents (fixedCmp g) (fixedOrder g) := by
  intro y x
  rw [fixedCmpSpec,Widths.characterized]
  rfl

theorem limitDecides : Represents limitCmp limitOrder := by
  intro y x
  rw [limitCmpSpec,Wide.literalSpec]
  rfl

def row (g d : Nat) (w : Word) := back g (encode d (pack w))
def seat (g d : Nat) (w : Word) := returnCode (Wide.seat g d (pack w))

theorem recover {g d : Nat} {w : Word} (h : Fits g d w) :
    clean g (row g d w) = encode d (pack w) ∧
    across (seat g d w) = Wide.seat g d (pack w) :=
  ⟨cleanBack (history h),acrossReturn ⟨doubleLegal h,by simp [Wide.seat,Wide.row,decoded]⟩⟩

/-- A stock proof contributes its entire order at one actual width.
    Only this lower-bound argument imports the existing Lifted maps. -/
theorem simultaneous {k : Nat} (i : Present k) :
    let m := i.toInput
    let d := (Target.budget m).2
    let g := k-2
    ∃ f : Nat → Word, Raw.Lifted (Target.program m) (Target.fits m) (Levels.order i) g f ∧
      (∀ x, Fits g d (f x)) ∧
      (∀ y x, test (fixedCmp g) (row g d (f y)) (row g d (f x)) = test i.code y x) ∧
      (∀ y x, test limitCmp (seat g d (f y)) (seat g d (f x)) = test i.code y x) := by
  let g := k-2
  let d := (Target.budget i.toInput).2
  obtain ⟨f,h⟩ := Target.embeds i.toInput (Levels.order i) (character (represents i))
    (Tier.Native.Ask.Static.gradeLimit i.toInput)
  have v (x : Nat) : Fits g d (f x) := by
    unfold Fits
    rw [Code.legalExact _ _ _ (Graded.accessible (clockStops g d))]
    exact h.valid x
  refine ⟨f,h,v,?_,?_⟩
  · intro y x
    rw [fixedCmpSpec,(recover (v y)).1,(recover (v x)).1,Widths.compareAt]
    simp only [Nat.lt_irrefl,ite_false,ite_true]
    exact (h.checked y x).trans (represents i y x).symm
  · intro y x
    rw [limitCmpSpec,(recover (v y)).2,(recover (v x)).2,Wide.fullSlice]
    exact (h.checked y x).trans (represents i y x).symm

theorem fixedExact (g : Nat) (full : Bool) :
    Same (Descent.descent (fixedOrder g)) (level (g+2) full) := by
  constructor
  · exact Tree.trans (Omega.descends (clean g) (fun h => h)) (Widths.exactAll g full).1
  · apply (Zero.strict (by omega) full _).mpr
    intro i
    obtain ⟨f,_,_,a,_⟩ := simultaneous i
    let d := (Target.budget i.toInput).2
    apply Omega.descends (fun x => row g d (f x))
    intro y x h
    apply (character (fixedDecides g) _ _).mp
    exact (a y x).trans ((character (represents i) _ _).mpr h)

theorem limitExact (full : Bool) :
    Same (Descent.descent limitOrder) (horizon full) := by
  constructor
  · exact Tree.trans (Omega.descends across (fun h => h)) (Wide.exactLiteral full).1
  · apply (allStrict full _).mpr
    intro k _ i
    obtain ⟨f,_,_,_,a⟩ := simultaneous i
    let d := (Target.budget i.toInput).2
    apply Omega.descends (fun x => seat (k-2) d (f x))
    intro y x h
    apply (character limitDecides _ _).mp
    exact (a y x).trans ((character (represents i) _ _).mpr h)

theorem fixedCuts (g : Nat) (full : Bool) (t : Tree Nat) :
    Earlier t (level (g+2) full) ↔ ∃ x, Same t (position (fixedOrder g) x) := by
  rw [← initial]
  exact ⟨fun u v => u (Tree.trans (fixedExact g full).2 v),
    fun u v => u (Tree.trans (fixedExact g full).1 v)⟩

theorem limitCuts (full : Bool) (t : Tree Nat) :
    Earlier t (horizon full) ↔ ∃ x, Same t (position limitOrder x) := by
  rw [← initial]
  exact ⟨fun u v => u (Tree.trans (limitExact full).2 v),
    fun u v => u (Tree.trans (limitExact full).1 v)⟩

/-- Each computed step is a strict descent of initial segments, not just
    a comparison of unclassified numbers. Position is semantic; no PR
    evaluation of ordinal values is needed or asserted. -/
theorem actualPositions {g d : Nat} (b : Raw.Body g d) (n : Nat)
    (h : Ready b Graded.start (n+1)) (full : Bool) :
    let s := Encoded.seed b
    let X := fun i => position (fixedOrder g) (test fixed i s)
    let Y := fun i => position limitOrder (test allGrades i s)
    Earlier (X (n+1)) (X n) ∧ Earlier (X n) (level (g+2) full) ∧
    Earlier (Y (n+1)) (Y n) ∧ Earlier (Y n) (horizon full) := by
  have a := (descent b n h).2
  exact ⟨(reflects _ _ _).mp ((character (fixedDecides g) _ _).mp a.1),
    (fixedCuts g full _).mpr ⟨_,Tree.refl _,Tree.refl _⟩,
    (reflects _ _ _).mp ((character limitDecides _ _).mp a.2),
    (limitCuts full _).mpr ⟨_,Tree.refl _,Tree.refl _⟩⟩

theorem notAtOwnGrade (g : Nat) (q : Z3Source.Pf) :
    Z3Source.infer (Z3Source.Ctx.empty (g+2)) q ≠
      some ⟨[],[WO (Formula.formula (fixedCmp g))]⟩ := by
  intro h
  let i : Target.Input (g+2) := ⟨_,q,h⟩
  exact Zero.properCap (k:=g+2) (by omega) (Target.budget i).2 true
    (Tree.trans (fixedExact g true).2 (Zero.upper i _ (fixedDecides _) true).2)

theorem escapes (q : Z3Source.Pf) : ¬ InUnion limitCmp q :=
  fun h => (within true h limitDecides).2.2.2.2 (limitExact true).2

#print axioms actualPositions
#print axioms notAtOwnGrade
#print axioms escapes

#print axioms fixedDecides
#print axioms limitDecides
#print axioms simultaneous
#print axioms fixedExact
#print axioms limitExact
end Aperture.Graded.PrimitiveDescent.Admitted

