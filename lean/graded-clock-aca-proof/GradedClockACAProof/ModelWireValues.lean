import GradedClockACAProof.ModelWireHit
import GradedClockArithmetic.ClosedOpening.ModelCertificateJoin

/-! Typed readback of the two stored decorated Wire boxes. The
argument conversion uses the opposite direction and the result
conversion uses the original direction. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelWireValues
open Aperture.PRA Aperture.PRA.Packed
open Aperture.Graded.Raw
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open ModelValue ModelGuard ModelControl ModelWireControl
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {B : Nat → M → Prop} {T : M → M → Prop} {n d : Nat}

theorem arrowValue (C : Physical.BoardClosed n d T) (a b a' b' : Form)
    (sa : Supported d (.arr a b)) (sb : Supported d (.arr a' b'))
    (U V : Nat → Nat) (r s z dir f : M) (u v : Stencil 0)
    (src : Value B T n d U (.arr a b) f r)
    (back : ∀ x,Value B T n d V a' x s →
      ModelValue.Good T (fun y=>Value B T n d U a y r) (wireOp u z (flip dir)) x)
    (forward : ∀ x,Value B T n d U b x r →
      ModelValue.Good T (fun y=>Value B T n d V b' y s) (wireOp v z dir) x) :
    Value B T n d V (.arr a' b') (protect (lit d) (arrowFrame u v z dir f)) s := by
  apply protectValue C _ sb _ _
  intro x hx k hk
  change T x (put 3 (arrowFrame u v z dir f) k)
  apply callArrowT C
  apply back x hx
  intro y hy
  have g := protectValue C (.arr a b) sa U r f src
  apply g y hy
  intro w hw
  exact forward w hw k hk

theorem pairValue (C : Physical.BoardClosed n d T) (a : Form)
    (ok : Supported d (.closed a)) (U V : Nat → Nat) (r s z dir f : M) (u : Stencil 0)
    (src : Value B T n d U (.closed a) f r)
    (inner : ∀ Y x,Value B T n d (fun _=>Y) a x (S r) →
      ModelValue.Good T (fun y=>Value B T n d (fun _=>Y) a y (S s)) (wireOp u (S z) dir) x) :
    Value B T n d V (.closed a) (protect (lit d) (pairFrame u z dir f)) s := by
  apply protectValue C _ ok _ _
  intro Y k hk
  rw [openingCode]
  change T (pairFrame u z dir f) (put 4 Z k)
  apply openPairT C
  have g := protectValue C (.closed a) ok U r f src
  change T (protect (lit d) f)
    (consN (pairN (lit 4) Z) (consN (wireOp u (S z) dir) k))
  rw [←openingCode]
  apply g Y
  intro y hy
  exact inner Y y hy k hk

theorem foldPairValue (C : Physical.BoardClosed n d T) (a : Form) (body : Fold.bodyOK d a)
    (U V : Nat → Nat) (r s z dir f : M) (u : Stencil 0)
    (blank : u.u = a.blankTree) (budget : u.h ≤ d)
    (map : linkAt (flip dir) Z (gapAt z) r = S s)
    (src : Value B T n d U (.fold a) f r) :
    Value B T n d V (.fold a) (protect (lit d) (pairFrame u z dir f)) s := by
  apply protectValue C (.fold a) body V s
  obtain ⟨t,old⟩ := src
  exact FoldModel.pairCertificate n d a s r z dir f Z t u body blank budget map old

#print axioms arrowValue
#print axioms pairValue
#print axioms foldPairValue
end Aperture.Graded.Port.Numerical.ModelWireValues
