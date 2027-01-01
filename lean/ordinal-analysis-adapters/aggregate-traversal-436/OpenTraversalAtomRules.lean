import OpenTraversalPairParity
import OpenTraversalModelAtoms

/-! Exact support membership for each actual numerical address
constructor. These equations support canonical label injectivity. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.ModelAddress NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {M : Type} [Ops M] [Model M]
local notation "Z" => (Z:M)
local notation "O" => (O:M)

theorem atomsUnit (i : M) : atomsM Z i=Z := by
  rw [atomsLocalModel];simp [atomLocalResult]

theorem atomsSum (t a i : M) (ht : t=Z∨t=O) : atomsM (mkAddress t a) i=atomsM a i := by
  rw [atomsLocalModel]
  rcases ht with rfl|rfl <;>
    simp [atomLocalResult,mkAddressNonzero,mkAddressTag,mkAddressPayload,litEq,
      show (Z:M)=lit 0 from rfl,show (O:M)=lit 1 from rfl]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false]
  all_goals exact False.elim

theorem atomsNil (i : M) : atomsM (mkAddress (lit 3) Z) i=Z := by
  rw [atomsLocalModel]
  simp [atomLocalResult,mkAddressNonzero,mkAddressTag,litEq,show (Z:M)=lit 0 from rfl]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false]

theorem atomsBinary (t a b i : M) (ht:t=lit 2∨t=lit 4) :
    atomsM (mkBinaryAddress t a b) i=O↔atomsM a i=O∨atomsM b i=O := by
  rw [atomsLocalModel]
  rcases ht with rfl|rfl <;>
    simp [atomLocalResult,mkBinaryAddress,mkAddressNonzero,mkAddressTag,mkAddressPayload,child0,child1,
      fstPair,sndPair,litEq,show (Z:M)=lit 0 from rfl]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false]
  all_goals by_cases h:atomsM a i=O <;> simp [h]

theorem atomsIndexed (j a i : M) (hj:parity j=O) :
    atomsM (mkBinaryAddress (lit 5) j a) i=atomsM a i := by
  rw [atomsLocalModel]
  simp [atomLocalResult,mkBinaryAddress,mkAddressNonzero,mkAddressTag,mkAddressPayload,child0,child1,
    fstPair,sndPair,litEq,show (Z:M)=lit 0 from rfl,hj,Equations.nz]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false,show (O:M)≠lit 0 from Equations.nz _]

theorem atomsEven (j i : M) (hj:parity j=Z) :
    atomsM (mkBinaryAddress (lit 5) j Z) i=O↔half j=i := by
  rw [atomsLocalModel]
  simp [atomLocalResult,mkBinaryAddress,mkAddressNonzero,mkAddressTag,mkAddressPayload,child0,child1,
    fstPair,sndPair,litEq,show (Z:M)=lit 0 from rfl,hj,Equations.nz]
  all_goals simp only [show ∀ t a : M,mkAddress t a≠lit 0 from mkAddressNonzero,ite_false]
  all_goals by_cases h:half j=i <;> simp [h,show (lit 0:M)≠O from zeroNeOne]

#print axioms atomsEven
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
