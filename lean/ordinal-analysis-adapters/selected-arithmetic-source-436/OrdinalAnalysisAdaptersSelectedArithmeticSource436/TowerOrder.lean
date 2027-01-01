import OrdinalAnalysisAdaptersGoodsteinMathlib436.AlphabetFormula
import OrdinalAnalysisAdaptersPAMathlib436.Interpretation

set_option autoImplicit false
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding
open OrdinalProperties.Goodstein OrdinalProperties.Goodstein.Coded
open _root_.Ordinal
open scoped _root_.Ordinal
attribute [local instance] Classical.propDecidable

/-- The original CNF depth alphabet, padded by invalid raw codes in
numerical order before all legal codes. This is a fixed PR comparator
on every natural number, not a proof-indexed list. -/
def towerComparator (j:Nat) : PR 2 :=
  let da := two domainCode (constant j) (.proj 0)
  let db := two domainCode (constant j) (.proj 1)
  eqIf da (constant 1)
    (eqIf db (constant 1) rawLess .zero)
    (eqIf db (constant 1) (constant 1)
      (ltIf (.proj 0) (.proj 1) (constant 1) .zero))

def towerLT (j a b:Nat) : Prop :=
  if domain j a then if domain j b then rawR a b else False
  else if domain j b then True else a<b

theorem towerComparatorExact (j a b:Nat) :
    test (towerComparator j) a b = if towerLT j a b then 1 else 0 := by
  unfold towerComparator test
  simp only [runEq,runTwo,runConstant,PR.eval,cons]
  change (if test domainCode j a = 1 then
    if test domainCode j b = 1 then test rawLess a b else 0
    else if test domainCode j b = 1 then 1 else
      (ltIf (.proj 0) (.proj 1) (constant 1) .zero : PR 2).eval (cons a (cons b Fin.elim0))) = _
  have raw : test rawLess a b = if rawR a b then 1 else 0 := by
    rw [←code_read a,←code_read b,rawLess_exact,code_read,code_read]
    unfold rawR
    split <;> simp_all
  rw [runLt]
  change (if test domainCode j a=1 then
    if test domainCode j b=1 then test rawLess a b else 0
    else if test domainCode j b=1 then 1 else if a<b then 1 else 0)=_
  rw [raw]
  unfold towerLT
  by_cases ha:domain j a <;> by_cases hb:domain j b
  · simp [ha,hb,(domainCodeExact _ _).mpr ha,(domainCodeExact _ _).mpr hb]
  · simp [ha,hb,(domainCodeExact _ _).mpr ha,mt (domainCodeExact _ _).mp hb]
  · simp [ha,hb,mt (domainCodeExact _ _).mp ha,(domainCodeExact _ _).mpr hb]
  · simp [ha,hb,mt (domainCodeExact _ _).mp ha,mt (domainCodeExact _ _).mp hb]

noncomputable def towerLabel (j a:Nat) : Ordinal.{0} :=
  if domain j a then ω+(read a).value else a

theorem towerLabelExact (j a b:Nat) : towerLT j a b ↔ towerLabel j a < towerLabel j b := by
  unfold towerLT towerLabel
  by_cases ha:domain j a <;> by_cases hb:domain j b
  · simp only [ha,hb,ite_true,rawR,add_lt_add_iff_left]
    exact RawE0.compare_cnf _ _ ha.1 hb.1
  · simp only [ha,hb,ite_true,ite_false]
    exact ⟨False.elim,fun h=>not_lt_of_ge (le_of_lt ((natCast_lt_omega0 b).trans_le le_self_add)) h⟩
  · simp only [ha,hb,ite_true,ite_false,true_iff]
    exact (natCast_lt_omega0 a).trans_le le_self_add
  · simp [ha,hb]

theorem towerLabelInjective (j:Nat) : Function.Injective (towerLabel j) := by
  intro a b h
  by_contra neq
  have cases : towerLT j a b ∨ towerLT j b a := by
    unfold towerLT
    by_cases ha:domain j a <;> by_cases hb:domain j b
    · simp only [ha,hb,ite_true,rawR]
      have e : (read a).value ≠ (read b).value := by
        intro eq
        apply neq
        have k:=RawE0.value_injective _ _ ha.1 hb.1 eq
        simpa only [code_read] using congrArg Coding.code k
      rcases lt_or_gt_of_ne e with l|l
      · exact Or.inl ((RawE0.compare_cnf _ _ ha.1 hb.1).mpr l)
      · exact Or.inr ((RawE0.compare_cnf _ _ hb.1 ha.1).mpr l)
    · simp [ha,hb]
    · simp [ha,hb]
    · simpa [ha,hb] using lt_or_gt_of_ne neq
  rcases cases with l|l
  · exact (lt_irrefl _) (h ▸ (towerLabelExact _ _ _).mp l)
  · exact (lt_irrefl _) (h ▸ (towerLabelExact _ _ _).mp l)

noncomputable def towerLabelEmbedding (j:Nat) : towerLT j ↪r (· < · : Ordinal.{0}→Ordinal.{0}→Prop) :=
  ⟨⟨towerLabel j,towerLabelInjective j⟩,fun {a b}=> (towerLabelExact j a b).symm⟩

noncomputable instance towerWO (j:Nat) : IsWellOrder Nat (towerLT j) :=
  (towerLabelEmbedding j).isWellOrder

theorem termTowerBelow (j:Nat) : (termTower j).ord<ε₀ := by
  induction j with
  | zero =>
    simp only [termTower,BlockTerm.ord_block,Nat.cast_one,mul_one,BlockTerm.ord_zero,add_zero,opow_zero]
    exact one_lt_omega0.trans (omega0_lt_epsilon 0)
  | succ j ih =>
    simp only [termTower,BlockTerm.ord_block,Nat.cast_one,mul_one,BlockTerm.ord_zero,add_zero]
    have h:ω^(termTower j).ord<ω^(ε₀:Ordinal.{0}):=(opow_lt_opow_iff_right one_lt_omega0).mpr ih
    rwa [omega0_opow_epsilon] at h

theorem towerChoice (j:Nat) (o:Ordinal.{0}) (h:o<(termTower j).ord) :
    ∃ a:Nat,domain j a ∧ (read a).value=o := by
  obtain ⟨a,ha,e⟩:=RawE0.complete o (h.trans (termTowerBelow j))
  refine ⟨code a,?_,by simpa [read_code] using e⟩
  unfold domain Alphabet
  rw [read_code]
  exact ⟨ha,(depthExact a j).mpr (e.symm ▸ h)⟩

noncomputable def towerPoint (j:Nat) (x:(termTower j).ord.ToType) : Nat :=
  Classical.choose (towerChoice j (Ordinal.ToType.toOrd x).val (Ordinal.ToType.toOrd x).property)

theorem towerPointSpec (j:Nat) (x:(termTower j).ord.ToType) :
    domain j (towerPoint j x) ∧ (read (towerPoint j x)).value= (Ordinal.ToType.toOrd x).val :=
  Classical.choose_spec (towerChoice j (Ordinal.ToType.toOrd x).val (Ordinal.ToType.toOrd x).property)

theorem towerPointExact (j:Nat) (x y:(termTower j).ord.ToType) :
    towerLT j (towerPoint j x) (towerPoint j y) ↔ x<y := by
  unfold towerLT
  have hx:=towerPointSpec j x
  have hy:=towerPointSpec j y
  simp only [hx.1,hy.1,ite_true,rawR]
  rw [RawE0.compare_cnf _ _ hx.1.1 hy.1.1,hx.2,hy.2]
  exact (Ordinal.ToType.mk.symm.lt_iff_lt)

noncomputable def towerLowerEmbedding (j:Nat) :
    (· < · : (termTower j).ord.ToType→(termTower j).ord.ToType→Prop) ↪r towerLT j :=
  ⟨⟨towerPoint j,fun x y h=>by
    have e:=congrArg (fun a=>(read a).value) h
    rw [(towerPointSpec j x).2,(towerPointSpec j y).2] at e
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext e)⟩,fun {x y}=>towerPointExact j x y⟩

theorem towerLower (j:Nat) : (termTower j).ord ≤ Ordinal.type (towerLT j) := by
  rw [←type_toType (termTower j).ord]
  exact (towerLowerEmbedding j).ordinal_type_le

theorem towerLabelBound (j a:Nat) : towerLabel j a<ω+(termTower j).ord := by
  unfold towerLabel
  by_cases h:domain j a
  · rw [ite_eq_left h,add_lt_add_iff_left]
    exact (depthExact _ _).mp h.2
  · rw [ite_eq_right h]
    exact (natCast_lt_omega0 a).trans_le le_self_add

noncomputable def towerUpperEmbedding (j:Nat) :
    towerLT j ↪r (· < · : (ω+(termTower j).ord).ToType→(ω+(termTower j).ord).ToType→Prop) :=
  ⟨⟨fun a=>Ordinal.ToType.mk ⟨towerLabel j a,towerLabelBound j a⟩,
    fun _ _ e=>towerLabelInjective j (congrArg Subtype.val (Ordinal.ToType.mk.injective e))⟩,
    fun {a b}=>by
      change Ordinal.ToType.mk (o:=ω+(termTower j).ord) ⟨towerLabel j a,towerLabelBound j a⟩ < Ordinal.ToType.mk ⟨towerLabel j b,towerLabelBound j b⟩ ↔ towerLT j a b
      rw [Ordinal.ToType.mk.lt_iff_lt]
      exact (towerLabelExact j a b).symm⟩

theorem towerUpper (j:Nat) : Ordinal.type (towerLT j)≤ω+(termTower j).ord := by
  rw [←type_toType (ω+(termTower j).ord)]
  exact (towerUpperEmbedding j).ordinal_type_le

theorem towerStrict (j:Nat) : Ordinal.type (towerLT j)<ε₀ := by
  apply (towerUpper j).trans_lt
  have h := isPrincipal_add_omega0_opow (ε₀:Ordinal.{0})
  rw [omega0_opow_epsilon] at h
  exact h (omega0_lt_epsilon 0) (termTowerBelow j)

theorem towerCofinal (o:Ordinal.{0}) (h:o<ε₀) :
    ∃ j, o<Ordinal.type (towerLT j) := by
  obtain ⟨n,hn⟩:=lt_epsilon_zero.mp h
  cases n with
  | zero => simp at hn
  | succ n =>
    refine ⟨n,?_⟩
    apply lt_of_lt_of_le _ (towerLower n)
    rw [termTowerValue]
    simpa [Function.iterate_succ_apply] using hn

theorem towerSup : (⨆ j, Ordinal.type (towerLT j))=ε₀ := by
  apply le_antisymm
  · exact Ordinal.iSup_le (fun j=> (towerStrict j).le)
  · by_contra h
    have lt : (⨆ j, Ordinal.type (towerLT j))<ε₀ := lt_of_not_ge h
    obtain ⟨j,hj⟩:=towerCofinal _ lt
    exact (not_lt_of_ge (Ordinal.le_iSup (fun j=>Ordinal.type (towerLT j)) j)) hj

#print axioms towerComparatorExact
#print axioms towerLabelInjective
#print axioms towerLower
#print axioms towerSup
end OrdinalAnalysisAdaptersSelectedArithmeticSource436
