import OrdinalAnalysisAdaptersAggregate436.EquationalAddressReceipts
import OrdinalAnalysisAdaptersAggregate436.EquationalLegacyAddress
import NativeReceiptCodecProof
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk.ReceiptProofPlan.Numeric NativeLongAsk.OrderSemantic

/-- Reuse the repository's actual finite numeric tree codec, including
its type/kind constructors. New tags encode equations, not computations. -/
def encEdge : EdgeReceipt→Tree
  | .beta k b a=>.fork (encKind k) (.fork (encTy b) (.fork (encTy a) (.atom 0)))
  | .arrL p b=>.fork (encEdge p) (.fork (encTy b) (.atom 1))
  | .arrR a p=>.fork (encTy a) (.fork (encEdge p) (.atom 2))
  | .all k p=>.fork (encKind k) (.fork (encEdge p) (.atom 3))
  | .lam k p=>.fork (encKind k) (.fork (encEdge p) (.atom 4))
  | .appL p a=>.fork (encEdge p) (.fork (encTy a) (.atom 5))
  | .appR f p=>.fork (encTy f) (.fork (encEdge p) (.atom 6))

def decEdge : Tree→Option EdgeReceipt
  | .fork k (.fork b (.fork a (.atom 0)))=>do
    pure (.beta (←decKind k) (←decTy b) (←decTy a))
  | .fork p (.fork b (.atom 1))=>do pure (.arrL (←decEdge p) (←decTy b))
  | .fork a (.fork p (.atom 2))=>do pure (.arrR (←decTy a) (←decEdge p))
  | .fork k (.fork p (.atom 3))=>do pure (.all (←decKind k) (←decEdge p))
  | .fork k (.fork p (.atom 4))=>do pure (.lam (←decKind k) (←decEdge p))
  | .fork p (.fork a (.atom 5))=>do pure (.appL (←decEdge p) (←decTy a))
  | .fork f (.fork p (.atom 6))=>do pure (.appR (←decTy f) (←decEdge p))
  | _=>none

@[simp] theorem rtEdge (p:EdgeReceipt):decEdge (encEdge p)=some p:=by
  induction p <;> simp_all [encEdge,decEdge]

def encEq : EqReceipt→Tree
  | .refl t=>.fork (encTy t) (.atom 0)
  | .edge p=>.fork (encEdge p) (.atom 1)
  | .symm p=>.fork (encEq p) (.atom 2)
  | .trans p q=>.fork (encEq p) (.fork (encEq q) (.atom 3))

def decEq : Tree→Option EqReceipt
  | .fork t (.atom 0)=> (decTy t).map .refl
  | .fork p (.atom 1)=> (decEdge p).map .edge
  | .fork p (.atom 2)=> (decEq p).map .symm
  | .fork p (.fork q (.atom 3))=>do pure (.trans (←decEq p) (←decEq q))
  | _=>none

@[simp] theorem rtEq (p:EqReceipt):decEq (encEq p)=some p:=by
  induction p <;> simp_all [encEq,decEq]

mutual
def encAddress : AddressReceipt→Tree
  | .unit p=>.fork (encEq p) (.atom 0)
  | .base i n p=>.fork (.atom i) (.fork (.atom n) (.fork (encEq p) (.atom 1)))
  | .left a b p x=>.fork (encTy a) (.fork (encTy b) (.fork (encEq p) (.fork (encAddress x) (.atom 2))))
  | .right a b p x=>.fork (encTy a) (.fork (encTy b) (.fork (encEq p) (.fork (encAddress x) (.atom 3))))
  | .pair a b p x y=>.fork (encTy a) (.fork (encTy b) (.fork (encEq p) (.fork (encAddress x) (.fork (encAddress y) (.atom 4)))))
  | .word a p xs=>.fork (encTy a) (.fork (encEq p) (.fork (encAddresses xs) (.atom 5)))
  | .index f n p x=>.fork (encTy f) (.fork (.atom n) (.fork (encEq p) (.fork (encAddress x) (.atom 6))))
def encAddresses : List AddressReceipt→Tree
  | []=>.atom 0
  | x::xs=>.fork (encAddress x) (encAddresses xs)
end

mutual
def decAddress : Tree→Option AddressReceipt
  | .fork p (.atom 0)=>(decEq p).map .unit
  | .fork (.atom i) (.fork (.atom n) (.fork p (.atom 1)))=>do pure (.base i n (←decEq p))
  | .fork a (.fork b (.fork p (.fork x (.atom 2))))=>do
    pure (.left (←decTy a) (←decTy b) (←decEq p) (←decAddress x))
  | .fork a (.fork b (.fork p (.fork x (.atom 3))))=>do
    pure (.right (←decTy a) (←decTy b) (←decEq p) (←decAddress x))
  | .fork a (.fork b (.fork p (.fork x (.fork y (.atom 4)))))=>do
    pure (.pair (←decTy a) (←decTy b) (←decEq p) (←decAddress x) (←decAddress y))
  | .fork a (.fork p (.fork xs (.atom 5)))=>do
    pure (.word (←decTy a) (←decEq p) (←decAddresses xs))
  | .fork f (.fork (.atom n) (.fork p (.fork x (.atom 6))))=>do
    pure (.index (←decTy f) n (←decEq p) (←decAddress x))
  | _=>none
termination_by t=>sizeOf t
decreasing_by all_goals simp_wf <;> omega
def decAddresses : Tree→Option (List AddressReceipt)
  | .atom 0=>some []
  | .fork x xs=>do pure ((←decAddress x)::(←decAddresses xs))
  | _=>none
termination_by t=>sizeOf t
decreasing_by all_goals simp_wf <;> omega
end

mutual
@[simp] theorem rtAddress (p:AddressReceipt):decAddress (encAddress p)=some p:=by
  cases p with
  | unit p=>simp [encAddress,decAddress]
  | base i n p=>simp [encAddress,decAddress]
  | left a b p x=>simp [encAddress,decAddress,rtAddress x]
  | right a b p x=>simp [encAddress,decAddress,rtAddress x]
  | pair a b p x y=>simp [encAddress,decAddress,rtAddress x,rtAddress y]
  | word a p xs=>simp [encAddress,decAddress,rtAddresses xs]
  | index f n p x=>simp [encAddress,decAddress,rtAddress x]
termination_by sizeOf p
decreasing_by all_goals simp_wf <;> omega
@[simp] theorem rtAddresses (ps:List AddressReceipt):decAddresses (encAddresses ps)=some ps:=by
  cases ps with
  | nil=>simp [encAddresses,decAddresses]
  | cons x xs=>simp [encAddresses,decAddresses,rtAddress x,rtAddresses xs]
termination_by sizeOf ps
decreasing_by all_goals simp_wf <;> omega
end

def certificateCode (p:AddressReceipt):Nat:=treeCode (encAddress p)
def certificateDecode (n:Nat):Option AddressReceipt:=decAddress (treeDecode n)

theorem certificateRoundtrip (p:AddressReceipt):certificateDecode (certificateCode p)=some p:=by
  simp [certificateCode,certificateDecode,tree_roundtrip]

/-- The actual numerical receipt verifier. Its result is the original
finite trace address code, not an evaluation trace or an ordinal value. -/
def numericRead (p:Nat→Nat→Bool)(r:Nat→Nat→Nat→Bool)(e:Ty)(n:Nat):Option Nat:=do
  let c←certificateDecode n
  let x←c.read p r e
  pure (legacy x).code

theorem numericReadExact (p:Nat→Nat→Bool)(r:Nat→Nat→Nat→Bool)
    (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)(hp:∀ i n,p i n=true↔P i n)
    (hr:∀ i a b,r i a b=true↔R i a b)(e:Ty)(a:Nat):
    (∃ n,numericRead p r e n=some a)↔∃ x,Valid P R e x∧(legacy x).code=a:=by
  constructor
  · rintro ⟨n,h⟩
    unfold numericRead at h
    cases hc:certificateDecode n with
    | none=>simp [hc] at h
    | some c=>
      cases hx:c.read p r e with
      | none=>simp [hc,hx] at h
      | some x=>
        simp [hc,hx] at h
        exact ⟨x,AddressReceipt.sound p r P R hp hr e c hx,h⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨c,hc⟩:=AddressReceipt.complete p r P R hp hr hx
    exact ⟨certificateCode c,by simp [numericRead,certificateRoundtrip,hc]⟩

#print axioms certificateRoundtrip
#print axioms numericReadExact
end NativeLongAsk.EquationalOrders
