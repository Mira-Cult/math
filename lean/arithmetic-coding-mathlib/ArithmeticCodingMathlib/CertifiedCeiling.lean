import ArithmeticCoding.SuccessorOrder
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Family

/-! The explicit primitive-recursive greatest-point extension has
ordinary ordinal type α+1. Hence any sound certificate predicate
closed under this code cannot attain its exact supremum. -/
set_option autoImplicit false
set_option warningAsError true
namespace ArithmeticCodingMathlib.CertifiedCeiling
open Aperture.Bridge Aperture.Code Ordinal
noncomputable section

def relation (p : PR 2) (x y : Nat) := test p x y=1

def successorCodeIso (p : PR 2) :
    Sum.Lex (relation p) (@emptyRelation Unit) ≃r relation (adjoinTop p) where
  toEquiv :=
    { toFun := fun x => match x with | .inl n=>n+1 | .inr _=>0
      invFun := fun x => match x with | 0=>.inr () | n+1=>.inl n
      left_inv := by intro x; cases x <;> simp
      right_inv := by intro x; cases x <;> rfl }
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [relation,adjoinTopExact]

theorem successorWellOrder (p : PR 2) [IsWellOrder Nat (relation p)] :
    IsWellOrder Nat (relation (adjoinTop p)) :=
  (successorCodeIso p).symm.toRelEmbedding.isWellOrder

def certifiedType (P : PR 2→Prop)
    (sound : ∀ p,P p→IsWellOrder Nat (relation p))
    (i : {p // P p}) : Ordinal.{0} := by
  letI := sound i.val i.property
  exact Ordinal.type (relation i.val)

theorem certificateCeilingStrict (P : PR 2→Prop)
    (sound : ∀ p,P p→IsWellOrder Nat (relation p))
    (close : ∀ p,P p→P (adjoinTop p)) (i : {p // P p}) :
    certifiedType P sound i < ⨆ j,certifiedType P sound j := by
  let j : {p // P p} := ⟨adjoinTop i.val,close i.val i.property⟩
  let _ := sound i.val i.property
  let _ := sound j.val j.property
  have he : certifiedType P sound j = certifiedType P sound i + 1 := by
    unfold certifiedType
    change Ordinal.type (relation (adjoinTop i.val)) = Ordinal.type (relation i.val)+1
    rw [← (successorCodeIso i.val).ordinalType_congr,Ordinal.type_sum_lex,Ordinal.type_unit]
  exact lt_of_lt_of_le (he ▸ lt_add_one (certifiedType P sound i)) (Ordinal.le_iSup _ j)

#print axioms successorCodeIso
#print axioms successorWellOrder
#print axioms certificateCeilingStrict
end
end ArithmeticCodingMathlib.CertifiedCeiling
