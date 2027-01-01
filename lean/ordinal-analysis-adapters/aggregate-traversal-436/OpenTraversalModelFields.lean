import OpenTraversalModelRelabel

/-! Constructor equations for actual relabelled raw addresses. -/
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

def mkAddress (t a : M) := S (pairN t a)
def mkBinaryAddress (t a b : M) := mkAddress t (pairN a b)

theorem mkAddressNonzero (t a : M) : mkAddress t a≠Z := Equations.nz _
theorem mkAddressTag (t a : M) : ModelAddress.tag (mkAddress t a)=t := by unfold ModelAddress.tag mkAddress;rw [predS,fstPair]
theorem mkAddressPayload (t a : M) : payload (mkAddress t a)=a := by unfold payload mkAddress;rw [predS,sndPair]
theorem mkBinaryLeft (t a b : M) : child0 (mkBinaryAddress t a b)=a := by unfold child0 mkBinaryAddress;rw [mkAddressPayload,fstPair]
theorem mkBinaryRight (t a b : M) : child1 (mkBinaryAddress t a b)=b := by unfold child1 mkBinaryAddress;rw [mkAddressPayload,sndPair]

theorem mkAddressRec (a : M) (h : a≠Z) : mkAddress (ModelAddress.tag a) (payload a)=a := by
  unfold mkAddress ModelAddress.tag payload
  rw [show pairN (F (P a)) (G (P a))=P a from Packed.decodePair _,pos h]

theorem mkBinaryRec (a : M) (h : a≠Z) : mkBinaryAddress (ModelAddress.tag a) (child0 a) (child1 a)=a := by
  unfold mkBinaryAddress child0 child1
  rw [show pairN (F (payload a)) (G (payload a))=payload a from Packed.decodePair _,mkAddressRec a h]

theorem relabelUnit (w : M) : relabelM Z w=Z := by rw [relabelLocalModel];simp [relabelLocalResult]

theorem relabelLeft {a w : M} (nz : a≠Z) (ta : tag a=Z) :
    relabelM a w=mkAddress Z (relabelM (payload a) w) := by
  rw [relabelLocalModel]
  simp [relabelLocalResult,nz,ta,mkAddress]

theorem relabelRight {a w : M} (nz : a≠Z) (ta : tag a=O) :
    relabelM a w=mkAddress O (relabelM (payload a) w) := by
  rw [relabelLocalModel]
  simp [relabelLocalResult,nz,ta,mkAddress,litEq,show (Z:M)=lit 0 from rfl,show (O:M)=lit 1 from rfl]
  all_goals intro e
  all_goals first | exact False.elim (nz e) | exact False.elim (Equations.nz _ e)

theorem relabelProduct {a w : M} (nz : a≠Z) (ta : tag a=lit 2) :
    relabelM a w=mkBinaryAddress (lit 2) (relabelM (child0 a) w) (relabelM (child1 a) w) := by
  rw [relabelLocalModel]
  simp [relabelLocalResult,nz,ta,mkBinaryAddress,mkAddress,litEq,show (Z:M)=lit 0 from rfl,show (O:M)=lit 1 from rfl]
  all_goals intro e
  all_goals first | exact False.elim (nz e) | exact False.elim (Equations.nz _ e)

theorem relabelExpNil {a w : M} (nz : a≠Z) (ta : tag a=lit 3) :
    relabelM a w=a := by
  rw [relabelLocalModel]
  simp [relabelLocalResult,nz,ta,litEq]
  intro e
  exact False.elim (Equations.nz _ e)

theorem relabelExpCons {a w : M} (nz : a≠Z) (ta : tag a=lit 4) :
    relabelM a w=mkBinaryAddress (lit 4) (relabelM (child0 a) w) (relabelM (child1 a) w) := by
  rw [relabelLocalModel]
  simp [relabelLocalResult,nz,ta,mkBinaryAddress,mkAddress,litEq,show (Z:M)=lit 0 from rfl,show (O:M)=lit 1 from rfl]
  all_goals intro e
  all_goals first | exact False.elim (nz e) | exact False.elim (Equations.nz _ e)

theorem relabelIndexed {a w : M} (nz : a≠Z) (ta : tag a=lit 5) (h : parity (child0 a)=O) :
    relabelM a w=mkBinaryAddress (lit 5) (child0 a) (relabelM (child1 a) w) := by
  rw [relabelLocalModel]
  simp [relabelLocalResult,nz,ta,h,mkBinaryAddress,mkAddress,litEq,show (Z:M)=lit 0 from rfl,show (O:M)=lit 1 from rfl]
  all_goals intro e
  all_goals first | exact False.elim (nz e) | exact False.elim (Equations.nz _ e)

theorem relabelAtom {a w : M} (nz : a≠Z) (ta : tag a=lit 5) (h : parity (child0 a)=Z) (t : child1 a=Z) :
    relabelM a w=mkBinaryAddress (lit 5) (dbl (Packed.Rows.slot (half (child0 a)) w)) Z := by
  rw [relabelLocalModel]
  simp [relabelLocalResult,nz,ta,h,t,mkBinaryAddress,mkAddress,litEq,show (Z:M)=lit 0 from rfl,show (O:M)=lit 1 from rfl]
  all_goals intro e
  all_goals first | exact False.elim (nz e) | exact False.elim (Equations.nz _ e)

#print axioms relabelAtom
#print axioms relabelProduct
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH

