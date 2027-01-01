import GradedClockACAProof.ModelTypedPool
import GradedClockACAProof.ModelNumber
import GradedClockACAProof.ModelWire
import GradedClockArithmetic.ClosedOpening.ModelRawOpening

/-! Opening laws for all accepted raw certificate rows, including
arbitrary cache values and nonzero model direction codes. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.RawCertificateOpen
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge
open Aperture.Graded.Raw
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized
open ModelTypedPool ModelLogical ModelValue ModelGuard ModelControl ModelNumber ModelWire ModelWireControl
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {B : Nat → M → Prop} {T : M → M → Prop} {n d : Nat}

theorem numberOpeningRaw {Q : Relation 2} (I : FullInduction B)
    (C : Physical.BoardClosed n d (Rel B Q)) (r i cache : M) :
    Value B (Rel B Q) n d (fun _=>0) (.closed Fold.numberBody)
      (frame 7 (pairN i O) cache) r := by
  intro Y k hk
  rw [openingCode]
  change Rel B Q (frame 7 (pairN i O) cache) (put 4 Z k)
  apply C
  intro a
  rw [Physical.openNumberRaw,O,condS]
  exact paysOut (hk _ (protectValue C Fold.numberBody (by trivial) (fun _=>Y)
    (S r) _ (numberBodyValue I C Y (S r) i Z)))

theorem guardOpeningRaw (C : Physical.BoardClosed n d T) (a : Form)
    (body : Fold.bodyOK d a) (r age child height m direction cache : M)
    (map : linkAt direction Z m age=S r)
    (old : Value B T n d (fun _=>0) (.closed a) child age) :
    Value B T n d (fun _=>0) (.closed a)
      (frame 9 (pairN height (pairN m (pairN direction child))) cache) r := by
  intro Y k hk
  rw [openingCode]
  change T _ (put 4 Z k)
  apply C
  intro u
  rw [Physical.openGuardRaw]
  rcases casesZS height with eq|⟨h,eq⟩
  · rw [eq,condZ]
    exact blocked C
  · rw [eq,condS,predS]
    apply paysOut
    change T child (consN (pairN (lit 4) Z) (put 6 (pairN h (pairN (liftAt Z m) direction)) k))
    rw [←openingCode]
    apply old Y
    intro y hy
    apply transportT C
    exact hk _ (guardValue C a a (fun _=>Y) (fun _=>Y) (liftAt Z m) direction
      (S age) (S r) h y (liftedMatch Y a body.2.1 (plainSupported _ _ body.1) map) hy)

theorem pairOpeningRaw (C : Physical.BoardClosed n d T) (a : Form)
    (body : Fold.bodyOK d a) (w : Stencil 0) (blank : w.u=a.blankTree) (budget : w.h≤d)
    (r age j direction child cache : M)
    (map : linkAt (flip direction) Z (gapAt j) age=S r)
    (old : Value B T n d (fun _=>0) (.closed a) child age) :
    Value B T n d (fun _=>0) (.closed a)
      (frame 6 (pairN (lit (stencilEncode w)) (pairN j (pairN direction child))) cache) r := by
  intro Y k hk
  rw [openingCode]
  change T _ (put 4 Z k)
  apply C
  intro u
  rw [Physical.openPairRaw]
  apply paysOut
  have ok : Supported d a := plainSupported _ _ body.1
  have protectedVal := protectValue C (.closed a) ⟨body.2.1,ok⟩ (fun _=>0) age child old
  change T (protect (lit d) child) (consN (pairN (lit 4) Z) (consN (wireOp w (S j) direction) k))
  rw [←openingCode]
  apply protectedVal Y
  intro y hy
  by_cases dir : direction=Z
  · subst direction
    rw [Physical.flipZero] at map
    have corr := blankCorr (B:=B) (T:=T) (n:=n) a body.2.1 ok Y (S j) (S age) (S r)
      (aboveZero j) (gapLiftMap j age r map)
    rw [←blank] at corr
    exact (wireValueAny C a a w _ _ (S j) (S age) (S r) corr budget).1 y hy k hk
  · rw [Physical.flipNonzero dir] at map
    have inverse := Physical.linkInverse _ _ _ _ _ map
    rw [Physical.flipZero] at inverse
    have corr := blankCorr (B:=B) (T:=T) (n:=n) a body.2.1 ok Y (S j) (S r) (S age)
      (aboveZero j) (gapLiftMap j r age inverse)
    rw [←blank] at corr
    exact (wireValueAny C a a w _ _ (S j) (S r) (S age) corr budget).2 direction dir y hy k hk

#print axioms numberOpeningRaw
#print axioms guardOpeningRaw
#print axioms pairOpeningRaw
end Aperture.Graded.Port.Numerical.RawCertificateOpen
