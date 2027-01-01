import NativeQueryComputability.CanonicalCoding

/-! Primitive-recursive destructor for the original native type code.
It preserves all five type constructors, including impredicative
application and abstraction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeSyntaxPrimcodable NativeQuery.NativeSyntaxNumbers
open Aperture.Bridge Aperture.Code Aperture.ComputabilityBridge
open scoped NativeQuery.NativeSyntaxPrimcodable

abbrev TyFields := Nat × Nat × Kind × Ty × Ty

def fields : Ty → TyFields
  | .var i => (0,i,.star,.var 0,.var 0)
  | .arr a b => (1,0,.star,a,b)
  | .all k b => (2,0,k,.var 0,b)
  | .lam k b => (3,0,k,.var 0,b)
  | .app a b => (4,0,.star,a,b)

def rawTagNumber (n : Nat) : Nat := unary (tagPR (.proj 0 : PR 1)) n
theorem rawTagNumberExact (n : Nat) : rawTagNumber n=rawTag n := by
  unfold rawTagNumber unary
  rw [tagPR_correct]
  rfl

theorem unaryPrim' (p : PR 1) : Primrec (unary p) :=
  (unaryPrim p).of_eq fun n=>by
    unfold unary
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>j.elim0) i

theorem tagPrim : Primrec rawTag :=
  (unaryPrim' _).of_eq rawTagNumberExact

theorem leftPrim : Primrec leftNat := unaryPrim' _
theorem rightPrim : Primrec rightNat := leftPrim.comp (unaryPrim' rightPR)

def decodeTy (n : Nat) : Ty := (Encodable.decode n).getD (.var 0)
def decodeKind (n : Nat) : Kind := (Encodable.decode n).getD .star

theorem decodeTyPrim : Primrec decodeTy :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)
theorem decodeKindPrim : Primrec decodeKind :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

theorem decodeTyExact (a : Ty) : decodeTy (tyCode a)=a := by
  unfold decodeTy
  change (Encodable.decode (Encodable.encode a)).getD _=a
  simp
theorem decodeKindExact (k : Kind) : decodeKind (kindCode k)=k := by
  unfold decodeKind
  change (Encodable.decode (Encodable.encode k)).getD _=k
  simp

def rawFields (n : Nat) : TyFields :=
  let t:=rawTag n
  (t,if t=0 then leftNat n/2 else 0,
    if t=2∨t=3 then decodeKind (leftNat n) else .star,
    if t=1∨t=4 then decodeTy (leftNat n) else .var 0,
    if t=0 then .var 0 else decodeTy (rightNat n))

theorem rawFieldsExact (a : Ty) : rawFields (tyCode a)=fields a := by
  unfold rawFields
  rw [tyTag_exact]
  cases a <;> simp [fields,tyTag,decodeTyExact,decodeKindExact]

theorem rawFieldsPrim : Primrec rawFields := by
  unfold rawFields
  exact tagPrim.pair
    ((Primrec.ite (Primrec.eq.comp tagPrim (Primrec.const 0))
      (Primrec.nat_div.comp leftPrim (Primrec.const 2)) (Primrec.const 0)).pair
    ((Primrec.ite ((Primrec.eq.comp tagPrim (Primrec.const 2)).or (Primrec.eq.comp tagPrim (Primrec.const 3)))
      (decodeKindPrim.comp leftPrim) (Primrec.const _)).pair
    ((Primrec.ite ((Primrec.eq.comp tagPrim (Primrec.const 1)).or (Primrec.eq.comp tagPrim (Primrec.const 4)))
      (decodeTyPrim.comp leftPrim) (Primrec.const _)).pair
    (Primrec.ite (Primrec.eq.comp tagPrim (Primrec.const 0)) (Primrec.const _) (decodeTyPrim.comp rightPrim)))))

theorem fieldsPrim : Primrec fields :=
  (rawFieldsPrim.comp Primrec.encode).of_eq rawFieldsExact

theorem tyCodePrim : Primrec tyCode := Primrec.encode

/-- The actual coded child order, with no rank or normalization oracle. -/
theorem childCodesLt (a : Ty) :
    (tyTag a = 1 ∨ tyTag a = 4 → tyCode (fields a).2.2.2.1 < tyCode a) ∧
    (tyTag a ≠ 0 → tyCode (fields a).2.2.2.2 < tyCode a) := by
  constructor
  · intro h
    have h' := child_lt (tyCode a) (Nat.ne_of_gt (tyCode_pos a))
    cases a <;> simp [tyTag,fields] at h ⊢ <;> simpa using h'.1
  · intro h
    have h' := child_lt (tyCode a) (Nat.ne_of_gt (tyCode_pos a))
    cases a <;> simp [tyTag,fields] at h ⊢ <;> simpa using h'.2

#print axioms fieldsPrim
#print axioms childCodesLt
end NativeLongAsk.OrderSemantic.ErasedSynthesis
