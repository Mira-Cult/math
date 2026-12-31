import NativeHistoricalTypedUpper
import FiniteOrderAnalysis.HenkinOrderSuccessor
import Mathlib.SetTheory.Ordinal.Basic

namespace NativeLongAsk.HistoricalQuietGraph
open Aperture.Levels Aperture.Bridge Z3Source Ordinal
open FiniteOrderAnalysis.HenkinOrderClosure
noncomputable section

def successorPresent {k : Nat} (hk : 2≤k) (i : Present k) : Present k where
  code := successorOrder i.code
  proof := Classical.choose (successorStock hk i.code ⟨i.proof,i.checked⟩)
  checked := Classical.choose_spec (successorStock hk i.code ⟨i.proof,i.checked⟩)
  binary y x := by rw [successorOrderExact]; by_cases hy:y=0 <;> by_cases hx:x=0 <;> simp [hy,hx,i.binary]
  irreflexive x := by
    rw [successorOrderExact]
    by_cases h : x=0
    · simp [h]
    · simp [h,i.irreflexive]
  transitive := by
    intro x y z
    simp only [successorOrderExact]
    by_cases hx : x=0 <;> by_cases hy : y=0 <;> by_cases hz : z=0 <;>
      simp [hx,hy,hz] ; exact i.transitive
  linear x y := by
    rw [successorOrderExact,successorOrderExact]
    cases x <;> cases y <;> simp [Aperture.Code.runPred]
    exact i.linear _ _

def successorCodeIso (p : PR 2) :
    Sum.Lex (fun x y=>test p x y=1) (@emptyRelation _root_.Unit) ≃r
      (fun x y=>test (successorOrder p) x y=1) where
  toEquiv :=
    { toFun := fun x => match x with | .inl n=>n+1 | .inr _=>0
      invFun := fun x => match x with | 0=>.inr () | n+1=>.inl n
      left_inv := by intro x; cases x <;> simp
      right_inv := by intro x; cases x <;> rfl }
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [successorOrderExact,Aperture.Code.runPred]

def successorPresentIso {k : Nat} (hk : 2≤k) (i : Present k) :
    Sum.Lex (presentRelation i) (@emptyRelation _root_.Unit) ≃r presentRelation (successorPresent hk i) :=
  successorCodeIso i.code

/-- The exact mathematical consequence for an arbitrary theory's
numerical proof predicate. Its only theory-specific closure premise
is the literal, explicit successor comparator, proved above for
every Stock grade. Other presentations (e.g. literal ACA₀ syntax)
may instantiate the same premise independently. -/
def certifiedType (P : PR 2→Prop)
    (sound : ∀ p,P p→IsWellOrder Nat (fun x y=>test p x y=1))
    (i : {p // P p}) : Ordinal.{0} := by
  letI := sound i.val i.property
  exact Ordinal.type (fun x y=>test i.val x y=1)

theorem certificateCeilingStrict (P : PR 2→Prop)
    (sound : ∀ p,P p→IsWellOrder Nat (fun x y=>test p x y=1))
    (close : ∀ p,P p→P (successorOrder p)) (i : {p // P p}) :
    certifiedType P sound i < ⨆ j,certifiedType P sound j := by
  let j : {p // P p} := ⟨successorOrder i.val,close i.val i.property⟩
  let _ := sound i.val i.property
  let _ := sound j.val j.property
  have he : certifiedType P sound j = certifiedType P sound i + 1 := by
    unfold certifiedType
    change Ordinal.type (fun x y=>test (successorOrder i.val) x y=1) =
      Ordinal.type (fun x y=>test i.val x y=1)+1
    rw [← (successorCodeIso i.val).ordinalType_congr,Ordinal.type_sum_lex,Ordinal.type_unit]
  exact lt_of_lt_of_le (he ▸ lt_add_one (certifiedType P sound i)) (Ordinal.le_iSup _ j)

theorem successorPresentType {k : Nat} (hk : 2≤k) (i : Present k) :
    Ordinal.type (presentRelation (successorPresent hk i)) = Ordinal.type (presentRelation i)+1 := by
  rw [← (successorPresentIso hk i).ordinalType_congr,Ordinal.type_sum_lex,Ordinal.type_unit]

/-- No literal Z_k certified primitive-recursive well-order attains
the exact ceiling. The successor-order acceptance is proved in the
actual source theory, uniformly in the external finite sort. -/
theorem stockCeilingStrict {k : Nat} (hk : 2≤k) (i : Present k) :
    Ordinal.type (presentRelation i) < gradeNorm k := by
  calc
    _ < Ordinal.type (presentRelation i)+1 := lt_add_one _
    _ = Ordinal.type (presentRelation (successorPresent hk i)) := (successorPresentType hk i).symm
    _ ≤ gradeNorm k := Ordinal.le_iSup _ _

#print axioms successorPresent
#print axioms successorCodeIso
#print axioms certificateCeilingStrict
#print axioms successorPresentIso
#print axioms successorPresentType
#print axioms stockCeilingStrict
end
end NativeLongAsk.HistoricalQuietGraph
