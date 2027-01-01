import GradedClockACAProof.ModelWireValues

/-! Actual bidirectional Wire conversion at every bounded stencil.
Only the fresh hit has a payload substitution. Closed boundaries
use blank subwires, preserving the newly bound zero slot. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelWire
open Aperture.PRA Aperture.PRA.Packed
open Aperture.Graded.Raw
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open ModelValue ModelGuard ModelControl ModelWireControl ModelWireHit ModelWireValues
open scoped Aperture.PRA.Packed

variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {B : Nat → M → Prop} {T : M → M → Prop} {n d : Nat}

inductive Corr (B : Nat → M → Prop) (T : M → M → Prop) (n d : Nat)
    (z r s : M) (U V : Nat → Nat) : Form → Form → Wire 0 → Prop where
  | blank {a b : Form} (h : Match B d (gapAt z) O r s U V a b) : Corr B T n d z r s U V a b .blank
  | hit (a : Form) (atZero : z=Z) (ok : Supported d a)
      (same : ∀ x,B (U 0) x ↔ Value B T n d V a x s) :
      Corr B T n d z r s U V (.slot 0) a (.hit 0)
  | arr {a b a' b' : Form} {u v : Wire 0} :
      Corr B T n d z r s U V a a' u → Corr B T n d z r s U V b b' v →
      Corr B T n d z r s U V (.arr a b) (.arr a' b') (.arr u v)
  | closed (a : Form) (map : linkAt O Z (gapAt z) r = S s)
      (fit : a.fits 1) (ok : Supported d a) :
      Corr B T n d z r s U V (.closed a) (.closed a) (.pair a.blankTree)
  | fold (a : Form) (map : linkAt O Z (gapAt z) r = S s) (ok : Fold.bodyOK d a) :
      Corr B T n d z r s U V (.fold a) (.fold a) (.pair a.blankTree)

omit [Aperture.PRA.Model M] in
theorem Match.support {m dir r s : M} {U V : Nat → Nat} {a b : Form}
    (h : Match B d m dir r s U V a b) : Supported d a ∧ Supported d b := by
  induction h with
  | out _ | slot _ _ _ _ => exact ⟨trivial,trivial⟩
  | arr _ _ ih jh => exact ⟨⟨ih.1,jh.1⟩,⟨ih.2,jh.2⟩⟩
  | closed a map fit ok => exact ⟨⟨fit,ok⟩,⟨fit,ok⟩⟩
  | fold a map ok => exact ⟨ok,ok⟩

omit [Aperture.PRA.Model M] in
theorem Corr.support {z r s : M} {U V : Nat → Nat} {a b : Form} {w : Wire 0}
    (h : Corr B T n d z r s U V a b w) : Supported d a ∧ Supported d b := by
  induction h with
  | blank h => exact Match.support h
  | hit a _ ok _ => exact ⟨trivial,ok⟩
  | arr _ _ ih jh => exact ⟨⟨ih.1,jh.1⟩,⟨ih.2,jh.2⟩⟩
  | closed a map fit ok => exact ⟨⟨fit,ok⟩,⟨fit,ok⟩⟩
  | fold a map ok => exact ⟨ok,ok⟩

theorem blankCorr (a : Form) (fit : a.fits 1) (ok : Supported d a)
    (Y : Nat) (z r s : M) (pos : Z <ₚ z) (map : linkAt O Z (gapAt z) r = S s) :
    Corr B T n d z r s (fun _=>Y) (fun _=>Y) a a a.blankTree := by
  induction a with
  | out => exact .blank (.out map)
  | slot i =>
    have hi : i < 1 := by simpa [Form.fits] using fit
    have : i=0 := by omega
    subst i
    exact .blank (.slot 0 0 (Physical.gapBelow _ _ _ _ pos) (fun _=>Iff.rfl))
  | arr a b ih jh =>
    simp only [Form.fits,Bool.and_eq_true] at fit
    exact .arr (ih fit.1 ok.1) (jh fit.2 ok.2)
  | closed a => exact .closed _ map ok.1 ok.2
  | fold a => exact .fold _ map ok

theorem aboveZero (z : M) : Z <ₚ S z := leSucc (leZ z)

theorem gapLiftMap (z r s : M) (map : linkAt O Z (gapAt z) r = S s) :
    linkAt O Z (gapAt (S z)) (S r) = S (S s) := by
  rw [Physical.gapSucc,Physical.liftAge,map,condS]

/-- Bidirectional continuation theorem: every legal Wire digit is
paid, the other digits have no successors. -/
private theorem wireAux (C : Physical.BoardClosed n d T) (j : Nat) (a b : Form) (w : Wire 0)
    (sz : w.height=j) (U V : Nat → Nat) (z r s : M)
    (corr : Corr B T n d z r s U V a b w) (h : Nat) (fit : w.height ≤ h) (budget : h ≤ d) :
    (∀ x,Value B T n d U a x r →
      ModelValue.Good T (fun y=>Value B T n d V b y s) (wireOp ⟨h,w,fit⟩ z Z) x) ∧
    (∀ dir,dir≠Z→∀ x,Value B T n d V b x s →
      ModelValue.Good T (fun y=>Value B T n d U a y r) (wireOp ⟨h,w,fit⟩ z dir) x) := by
  induction j using Nat.strongRecOn generalizing a b w U V z r s h with
  | ind j ih =>
    cases corr with
    | blank rel =>
      constructor
      · intro x hx k hk
        apply blankT C
        rw [Physical.flipZero]
        exact hk _ (guardValue C _ _ U V (gapAt z) O r s (lit d) x rel hx)
      · intro dir nz x hx k hk
        apply blankT C
        rw [Physical.flipNonzero nz]
        have rev := rel.reverse
        rw [Physical.flipNonzero Physical.oneNonzero] at rev
        exact hk _ (guardValue C _ _ V U (gapAt z) Z s r (lit d) x rev hx)
    | hit a zero ok same =>
      subst z
      exact ⟨fun x hx=>hitForward C _ ok U V r s same h x hx,
        fun dir nz x hx=>hitBackwardDir C _ ok U V r s same h dir nz x hx⟩
    | arr ca cb =>
      rename_i a b a' b' u v
      have fu : u.height≤h-1 := by simp [Wire.height] at fit; omega
      have fv : v.height≤h-1 := by simp [Wire.height] at fit; omega
      have bu : h-1≤d := by omega
      have ra := ih u.height (by rw [←sz]; simp [Wire.height]; omega) a a' u rfl U V z r s ca (h-1) fu bu
      have rb := ih v.height (by rw [←sz]; simp [Wire.height]; omega) b b' v rfl U V z r s cb (h-1) fv bu
      let uu : Stencil 0 := ⟨h-1,u,fu⟩
      let vv : Stencil 0 := ⟨h-1,v,fv⟩
      constructor
      · intro x hx k hk
        apply arrowT C
        apply hk
        apply arrowValue C a b a' b' ⟨ca.support.1,cb.support.1⟩ ⟨ca.support.2,cb.support.2⟩
          U V r s z Z x uu vv hx
        · rw [Physical.flipZero]
          exact ra.2 O Physical.oneNonzero
        · exact rb.1
      · intro dir nz x hx k hk
        apply arrowT C
        apply hk
        apply arrowValue C a' b' a b ⟨ca.support.2,cb.support.2⟩ ⟨ca.support.1,cb.support.1⟩
          V U s r z dir x uu vv hx
        · rw [Physical.flipNonzero nz]
          exact ra.1
        · exact rb.2 dir nz
    | closed a map bound ok =>
      have f : a.blankTree.height≤h-1 := by simp [Wire.height] at fit; omega
      have bd : h-1≤d := by omega
      let uu : Stencil 0 := ⟨h-1,a.blankTree,f⟩
      have recurse (Y : Nat) := ih a.blankTree.height (by rw [←sz]; simp [Wire.height])
        a a a.blankTree rfl (fun _=>Y) (fun _=>Y) (S z) (S r) (S s)
        (blankCorr a bound ok Y (S z) (S r) (S s) (aboveZero z) (gapLiftMap z r s map)) (h-1) f bd
      constructor
      · intro x hx k hk
        apply pairT C
        apply hk
        exact pairValue C a ⟨bound,ok⟩ U V r s z Z x uu hx (fun Y=>(recurse Y).1)
      · intro dir nz x hx k hk
        apply pairT C
        apply hk
        exact pairValue C a ⟨bound,ok⟩ V U s r z dir x uu hx (fun Y=>(recurse Y).2 dir nz)
    | fold a map ok =>
      have f : a.blankTree.height≤h-1 := by simp [Wire.height] at fit; omega
      have bd : h-1≤d := by omega
      let uu : Stencil 0 := ⟨h-1,a.blankTree,f⟩
      constructor
      · intro x hx k hk
        apply pairT C
        apply hk
        apply foldPairValue C a ok U V r s z Z x uu rfl bd _ hx
        rwa [Physical.flipZero]
      · intro dir nz x hx k hk
        apply pairT C
        apply hk
        apply foldPairValue C a ok V U s r z dir x uu rfl bd _ hx
        rw [Physical.flipNonzero nz]
        have e := Physical.linkInverse _ _ _ _ _ map
        rwa [Physical.flipNonzero Physical.oneNonzero] at e

theorem wireValueAny (C : Physical.BoardClosed n d T) (a b : Form) (w : Stencil 0)
    (U V : Nat → Nat) (z r s : M) (corr : Corr B T n d z r s U V a b w.u) (budget : w.h ≤ d) :
    (∀ x,Value B T n d U a x r →
      ModelValue.Good T (fun y=>Value B T n d V b y s) (wireOp w z Z) x) ∧
    (∀ dir,dir≠Z→∀ x,Value B T n d V b x s →
      ModelValue.Good T (fun y=>Value B T n d U a y r) (wireOp w z dir) x) :=
  wireAux C _ a b w.u rfl U V z r s corr w.h w.fits budget

theorem wireValue (C : Physical.BoardClosed n d T) (a b : Form) (w : Stencil 0)
    (U V : Nat → Nat) (z r s : M) (corr : Corr B T n d z r s U V a b w.u) (budget : w.h ≤ d) :
    (∀ x,Value B T n d U a x r →
      ModelValue.Good T (fun y=>Value B T n d V b y s) (wireOp w z Z) x) ∧
    (∀ x,Value B T n d V b x s →
      ModelValue.Good T (fun y=>Value B T n d U a y r) (wireOp w z O) x) :=
  let e:=wireValueAny C a b w U V z r s corr budget
  ⟨e.1,e.2 O Physical.oneNonzero⟩

theorem plugCorr (a A : Form) (fit : a.fits 1) (ok : Supported d a) (operand : Supported d A)
    (U V : Nat → Nat) (r : M) (same : ∀ x,B (U 0) x ↔ Value B T n d V A x r) :
    Corr B T n d Z (S r) r U V a (Form.plug A a) (a.stencil 0) := by
  have map : linkAt O Z (gapAt Z) (S r) = S r :=
    Physical.gapBackward O Z Z (S r) Physical.oneNonzero (aboveZero r)
  induction a with
  | out => exact .blank (.out map)
  | slot i =>
    have hi : i<1 := by simpa [Form.fits] using fit
    have : i=0 := by omega
    subst i
    exact .hit A rfl operand same
  | arr a b ih jh =>
    simp only [Form.fits,Bool.and_eq_true] at fit
    exact .arr (ih fit.1 ok.1) (jh fit.2 ok.2)
  | closed a =>
    rw [show (Form.closed a).stencil 0 = .pair a.blankTree from
      congrArg Wire.pair (Form.silent ok.1 (by decide))]
    exact .closed _ map ok.1 ok.2
  | fold a =>
    rw [Form.folded ok.2.1]
    exact .fold _ map ok

#print axioms wireValue
#print axioms plugCorr
end Aperture.Graded.Port.Numerical.ModelWire
