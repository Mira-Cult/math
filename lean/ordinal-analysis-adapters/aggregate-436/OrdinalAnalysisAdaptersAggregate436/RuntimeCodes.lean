import OrdinalAnalysisAdaptersAggregate436.ErasedRuntime
import OrdinalAnalysisAdaptersAggregate436.AddressValidityPR
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure
open Aperture.Code Aperture.KB Aperture.Bridge
open Aperture.Batch (encode decode decoded encoded)

def tagged (tag payload : Nat) : Nat := encode tag payload+1
def tagOf (n : Nat) : Nat := (decode (n-1)).1
def payloadOf (n : Nat) : Nat := (decode (n-1)).2
@[simp] theorem tagTagged (t p : Nat) : tagOf (tagged t p)=t := by simp [tagOf,tagged,decoded]
@[simp] theorem payloadTagged (t p : Nat) : payloadOf (tagged t p)=p := by simp [payloadOf,tagged,decoded]
theorem taggedPositive (t p : Nat) : tagged t p>0 := by simp [tagged]
theorem tagBound (t p : Nat) : p<tagged t p := by
  have h:=encodeGeRight t p
  simp [tagged];omega

def shapeCode : Shape → Nat
  | .var i=>tagged 0 i
  | .lam b=>tagged 1 (shapeCode b)
  | .app f a=>tagged 2 (encode (shapeCode f) (shapeCode a))
  | .gen b=>tagged 3 (shapeCode b)
  | .spec f=>tagged 4 (shapeCode f)
  | .ask f=>tagged 5 (shapeCode f)

mutual
def valueCode : SValue → Nat
  | .closure b e=>tagged 0 (encode (shapeCode b) (envCode e))
  | .poly b e=>tagged 1 (encode (shapeCode b) (envCode e))
  | .zero=>tagged 2 0
  | .one=>tagged 3 0
  | .plus=>tagged 4 0
  | .plusLeft a=>tagged 5 (valueCode a)
  | .times=>tagged 6 0
  | .timesLeft a=>tagged 7 (valueCode a)
  | .power=>tagged 8 0
  | .sum=>tagged 9 0
  | .add a b=>tagged 10 (encode (valueCode a) (valueCode b))
  | .product a b=>tagged 11 (encode (valueCode a) (valueCode b))
  | .exp a=>tagged 12 (valueCode a)
  | .indexed f=>tagged 13 (valueCode f)
def envCode : List SValue → Nat
  | []=>0
  | a::e=>encode (valueCode a) (envCode e)+1
end

theorem envCodePacked (e : List SValue) : envCode e=pack (e.map valueCode) := by
  induction e with
  | nil=>rfl
  | cons a e ih=>simp [envCode,pack,ih]

theorem valueCodePositive (v : SValue) : valueCode v>0 := by
  cases v <;> exact taggedPositive _ _

def taskCode : STask → Nat
  | .eval t e=>tagged 0 (encode (shapeCode t) (envCode e))
  | .app f a=>tagged 1 (encode (valueCode f) (valueCode a))
  | .spec f=>tagged 2 (valueCode f)

def evalCode (t e : Nat) := tagged 0 (encode t e)
def appCode (f a : Nat) := tagged 1 (encode f a)
def specCode (f : Nat) := tagged 2 f

def receipt (task value a b c : Nat) : Nat :=
  encode task (encode value (encode a (encode b c)))+1

def receiptTask (r : Nat) := (decode (r-1)).1
def receiptValue (r : Nat) := (decode ((decode (r-1)).2)).1
def receiptA (r : Nat) := (decode (decode (decode (r-1)).2).2).1
def receiptB (r : Nat) := (decode (decode (decode (decode (r-1)).2).2).2).1
def receiptC (r : Nat) := (decode (decode (decode (decode (r-1)).2).2).2).2

@[simp] theorem receiptTaskExact (q v a b c : Nat) : receiptTask (receipt q v a b c)=q := by simp [receiptTask,receipt,decoded]
@[simp] theorem receiptValueExact (q v a b c : Nat) : receiptValue (receipt q v a b c)=v := by simp [receiptValue,receipt,decoded]
@[simp] theorem receiptAExact (q v a b c : Nat) : receiptA (receipt q v a b c)=a := by simp [receiptA,receipt,decoded]
@[simp] theorem receiptBExact (q v a b c : Nat) : receiptB (receipt q v a b c)=b := by simp [receiptB,receipt,decoded]
@[simp] theorem receiptCExact (q v a b c : Nat) : receiptC (receipt q v a b c)=c := by simp [receiptC,receipt,decoded]

theorem receiptPositive (q v a b c : Nat) : receipt q v a b c>0 := by simp [receipt]
theorem receiptChildrenBound (q v a b c : Nat) : a<receipt q v a b c ∧ b<receipt q v a b c ∧ c<receipt q v a b c := by
  have h₀:=encodeGeRight q (encode v (encode a (encode b c)))
  have h₁:=encodeGeRight v (encode a (encode b c))
  have h₂:=encodeGeLeft a (encode b c)
  have h₃:=encodeGeRight a (encode b c)
  have h₄:=encodeGeLeft b c
  have h₅:=encodeGeRight b c
  simp [receipt];omega

theorem receiptEta (r : Nat) (h : r>0) :
    receipt (receiptTask r) (receiptValue r) (receiptA r) (receiptB r) (receiptC r)=r := by
  unfold receipt receiptTask receiptValue receiptA receiptB receiptC
  rw [encoded,encoded,encoded,encoded];omega

def numericEnvLookup (e i : Nat) : Nat := ((unpack e)[i]?).getD 0

theorem numericEnvLookupExact (e : List SValue) (i : Nat) :
    numericEnvLookup (envCode e) i=(e[i]?.map valueCode).getD 0 := by
  rw [numericEnvLookup,envCodePacked,unpack_pack,List.getElem?_map]

#print axioms receiptChildrenBound
#print axioms numericEnvLookupExact
end NativeLongAsk.OrderSemantic