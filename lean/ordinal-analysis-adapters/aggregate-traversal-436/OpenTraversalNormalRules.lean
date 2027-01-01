import OpenTraversalRelativeOrder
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

theorem normalUnit (a : M) :
    before Z a=Z ∧ before a Z=Z := by
  constructor
  · rw [beforeLocal];simp [localResult]
  · rw [beforeLocal];simp [localResult]

theorem normalLeft (a b : M) :
    before (mkAddress Z a) (mkAddress Z b)=before a b := by
  rw [beforeLocal]
  simp [localResult,mkAddressNonzero,mkAddressTag,mkAddressPayload,show (Z:M)=lit 0 from rfl]
  simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false]

theorem normalRight (a b : M) :
    before (mkAddress O a) (mkAddress O b)=before a b := by
  rw [beforeLocal]
  simp [localResult,mkAddressNonzero,mkAddressTag,mkAddressPayload,show (O:M)=lit 1 from rfl,
    show (Z:M)=lit 0 from rfl,litEq]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

theorem normalSumCross (a b : M) :
    before (mkAddress Z a) (mkAddress O b)=O := by
  rw [beforeLocal]
  simp [localResult,mkAddressNonzero,mkAddressTag,mkAddressPayload,show (O:M)=lit 1 from rfl,
    show (Z:M)=lit 0 from rfl,litEq]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

theorem normalBinary (t a b c d : M) (ht : t=lit 2∨t=lit 4) :
    before (mkBinaryAddress t a b) (mkBinaryAddress t c d) =
      if before a c=Z then if a=c then before b d else Z else O := by
  rw [beforeLocal]
  rcases ht with rfl|rfl <;> simp [localResult,mkBinaryAddress,mkAddressNonzero,mkAddressTag,
    mkAddressPayload,child0,child1,fstPair,sndPair,litEq,show (Z:M)=lit 0 from rfl]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

theorem normalExpCross (a b : M) :
    before (mkAddress (lit 3) Z) (mkBinaryAddress (lit 4) a b)=O := by
  rw [beforeLocal]
  simp [localResult,mkBinaryAddress,mkAddressNonzero,mkAddressTag,
    mkAddressPayload,child0,child1,fstPair,sndPair,litEq,show (Z:M)=lit 0 from rfl]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

theorem normalIndexed (i j a b : M) :
    before (mkBinaryAddress (lit 5) i a) (mkBinaryAddress (lit 5) j b)=
      if j≤ₚ i then if i=j then before a b else Z else O := by
  rw [beforeLocal]
  simp [localResult,mkBinaryAddress,mkAddressNonzero,mkAddressTag,
    mkAddressPayload,child0,child1,fstPair,sndPair,litEq,show (Z:M)=lit 0 from rfl,
    Equations.nz]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

theorem mkAddressInject {t u a b : M} (h : mkAddress t a=mkAddress u b) : t=u∧a=b := by
  exact ⟨by simpa only [mkAddressTag] using congrArg ModelAddress.tag h,
    by simpa only [mkAddressPayload] using congrArg payload h⟩

theorem mkBinaryInject {t u a b c d : M} (h : mkBinaryAddress t a b=mkBinaryAddress u c d) :
    t=u∧a=c∧b=d := by
  exact ⟨(mkAddressInject h).1,by simpa only [mkBinaryLeft] using congrArg child0 h,
    by simpa only [mkBinaryRight] using congrArg child1 h⟩

theorem dblInject {x y : M} (h : dbl x=dbl y) : x=y := by
  simpa only [halfEven] using congrArg half h

theorem normalAtomCompare (x y : M) :
    before (mkBinaryAddress (lit 5) (dbl x) Z) (mkBinaryAddress (lit 5) (dbl y) Z) =
      if dbl y≤ₚ dbl x then Z else O := by
  rw [normalIndexed]
  by_cases h:dbl y≤ₚ dbl x
  · rw [ite_eq_left h]
    by_cases eq:dbl x=dbl y
    · rw [ite_eq_left eq, (normalUnit Z).1]
      exact (ite_eq_left h).symm
    · rw [ite_eq_right eq]
      exact (ite_eq_left h).symm
  · rw [ite_eq_right h]
    exact (ite_eq_right h).symm

theorem normalReverseSum (a b : M) : before (mkAddress O a) (mkAddress Z b)=Z := by
  rw [beforeLocal]
  simp [localResult,mkAddressNonzero,mkAddressTag,mkAddressPayload,show (O:M)=lit 1 from rfl,
    show (Z:M)=lit 0 from rfl,litEq]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false]

theorem normalNilRight (a b : M) : before (mkBinaryAddress (lit 4) a b) (mkAddress (lit 3) Z)=Z := by
  rw [beforeLocal]
  simp [localResult,mkBinaryAddress,mkAddressNonzero,mkAddressTag,mkAddressPayload,litEq,show (Z:M)=lit 0 from rfl]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false]

theorem normalNilSelf : before (mkAddress (lit 3) Z) (mkAddress (lit 3) Z)=Z := by
  rw [beforeLocal]
  simp [localResult,mkAddressNonzero,mkAddressTag,mkAddressPayload,litEq,show (Z:M)=lit 0 from rfl]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false]

#print axioms normalAtomCompare
#print axioms mkBinaryInject
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
