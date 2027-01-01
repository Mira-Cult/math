import OpenTraversalRelativeCompare
import OpenTraversalModelFields

/-! Constructor equations for the auxiliary relative atom comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.ModelAddress NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {M : Type} [Ops M] [Model M]
local notation "Z" => (Z:M)
local notation "O" => (O:M)

theorem relativeUnit (p : PR 2) (a : M) :
    relativeM p Z a=Z ∧ relativeM p a Z=Z := by
  constructor
  · rw [relativeLocal];simp [relativeResult]
  · rw [relativeLocal];simp [relativeResult]

theorem relativeLeft (p : PR 2) (a b : M) :
    relativeM p (mkAddress Z a) (mkAddress Z b)=relativeM p a b := by
  rw [relativeLocal]
  simp [relativeResult,mkAddressNonzero,mkAddressTag,mkAddressPayload,show (Z:M)=lit 0 from rfl]
  simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false]

theorem relativeRight (p : PR 2) (a b : M) :
    relativeM p (mkAddress O a) (mkAddress O b)=relativeM p a b := by
  rw [relativeLocal]
  simp [relativeResult,mkAddressNonzero,mkAddressTag,mkAddressPayload,show (O:M)=lit 1 from rfl,
    show (Z:M)=lit 0 from rfl,litEq]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

theorem relativeSumCross (p : PR 2) (a b : M) :
    relativeM p (mkAddress Z a) (mkAddress O b)=O := by
  rw [relativeLocal]
  simp [relativeResult,mkAddressNonzero,mkAddressTag,mkAddressPayload,show (O:M)=lit 1 from rfl,
    show (Z:M)=lit 0 from rfl,litEq]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

theorem relativeBinary (p : PR 2) (t a b c d : M) (ht : t=lit 2∨t=lit 4) :
    relativeM p (mkBinaryAddress t a b) (mkBinaryAddress t c d) =
      if relativeM p a c=Z then if a=c then relativeM p b d else Z else O := by
  rw [relativeLocal]
  rcases ht with rfl|rfl <;> simp [relativeResult,mkBinaryAddress,mkAddressNonzero,mkAddressTag,
    mkAddressPayload,child0,child1,fstPair,sndPair,litEq,show (Z:M)=lit 0 from rfl]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

theorem relativeExpCross (p : PR 2) (a b : M) :
    relativeM p (mkAddress (lit 3) Z) (mkBinaryAddress (lit 4) a b)=O := by
  rw [relativeLocal]
  simp [relativeResult,mkBinaryAddress,mkAddressNonzero,mkAddressTag,
    mkAddressPayload,child0,child1,fstPair,sndPair,litEq,show (Z:M)=lit 0 from rfl]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

theorem relativeOdd (p : PR 2) (i j a b : M) (hi:parity i=O) (hj:parity j=O) :
    relativeM p (mkBinaryAddress (lit 5) i a) (mkBinaryAddress (lit 5) j b)=
      if j≤ₚ i then if i=j then relativeM p a b else Z else O := by
  rw [relativeLocal]
  simp [relativeResult,mkBinaryAddress,mkAddressNonzero,mkAddressTag,
    mkAddressPayload,child0,child1,fstPair,sndPair,litEq,show (Z:M)=lit 0 from rfl,
    hi,hj,Equations.nz]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

theorem relativeAtom (p : PR 2) (x y : M) :
    relativeM p (mkBinaryAddress (lit 5) (dbl x) Z) (mkBinaryAddress (lit 5) (dbl y) Z)=at2 p x y := by
  rw [relativeLocal]
  simp [relativeResult,mkBinaryAddress,mkAddressNonzero,mkAddressTag,
    mkAddressPayload,child0,child1,fstPair,sndPair,litEq,show (Z:M)=lit 0 from rfl,
    parityEven,halfEven]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

#print axioms relativeAtom
#print axioms relativeBinary
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
