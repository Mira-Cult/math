import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericOrder
set_option autoImplicit false
namespace ClassicalBuchholz.FullNumeric
open Ordinal Order ClassicalBuchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (uncode code_uncode uncode_code code_injective)
open scoped Ordinal
local notation "rawCode" => ParameterFreeReaders.Buchholz.code

def valid (n : Nat) : Prop := unary countableValidPR n=1
instance (n : Nat) : Decidable (valid n) := inferInstanceAs (Decidable (unary countableValidPR n=1))

def paddedLT (a b : Nat) : Prop :=
  if valid a then valid b ∧ test comparePR a b=1
  else valid b ∨ a<b

def paddedCompare : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  eqIf (one countableValidPR a) (inc .zero)
    (eqIf (one countableValidPR b) (inc .zero) comparePR .zero)
    (eqIf (one countableValidPR b) (inc .zero) (inc .zero) (ltIf a b (inc .zero) .zero))

theorem paddedRawExact (a b : Nat) :
    test paddedCompare a b=1 ↔ paddedLT a b := by
  unfold test paddedCompare
  simp only [runEq,runOne,runInc,runLt]
  change (if unary countableValidPR a=1 then
    (if unary countableValidPR b=1 then test comparePR a b else 0)
    else if unary countableValidPR b=1 then 1 else if a<b then 1 else 0)=1 ↔ _
  by_cases ha : valid a <;> by_cases hb : valid b <;> simp [paddedLT,valid] at ha hb ⊢ <;> simp [ha,hb]

def decodeValid (n : {a : Nat // valid a}) : ClassicalBuchholz.Full.CountableTerm :=
  ⟨liftTerm (uncode n.val),(countableValidExact n.val).mp n.property⟩

def encodeValid (t : ClassicalBuchholz.Full.CountableTerm) : {a : Nat // valid a} :=
  ⟨rawCode (lowerTerm t.val),(countableValidExact _).mpr (by rw [uncode_code,lift_lower]; exact t.property)⟩

theorem encode_decode (n : {a : Nat // valid a}) : encodeValid (decodeValid n)=n :=
  Subtype.ext (by simp [encodeValid,decodeValid,lower_lift,code_uncode])
theorem decode_encode (t : ClassicalBuchholz.Full.CountableTerm) : decodeValid (encodeValid t)=t :=
  Subtype.ext (by simp [encodeValid,decodeValid,uncode_code,lift_lower])

theorem validCompare (a b : {n : Nat // valid n}) :
    test comparePR a.val b.val=1 ↔ (ClassicalBuchholz.Full.countableIso (decodeValid a)).val <
      (ClassicalBuchholz.Full.countableIso (decodeValid b)).val :=
  (codeBefore a.val b.val).trans (ClassicalBuchholz.Full.countableIso_exact (decodeValid a) (decodeValid b))



theorem omega_lt_benchmark : ω < Full.fullBenchmark := by
  have e : (1 : Ord)=Full.psi (some 0) 0 := by rw [Full.psi_zero]; rfl
  have he : (1 : Ord)∈Full.C 1 (some 0) := by
    have hc : Full.psi (some 0) 0∈Full.C 1 (some 0) :=
      Full.C_collapse (show (0 : Ord)<1 by simp)
        (Full.C_base (Full.markerFull_pos _)) (Full.C_base (Full.markerFull_pos _))
    rw [←e] at hc
    exact hc
  have hp := Full.psi_strict (v:=some 0) (a:=0) (b:=1) (by simp) (Full.C_base (Full.markerFull_pos _))
  rw [←e] at hp
  obtain ⟨x,hx⟩ := principal_rep (Full.psi_principal (some 0) 1)
  have hxpos : 0<x := by
    by_contra! h
    have hzero : x=0 := le_antisymm h zero_le
    subst x
    simp at hx
    exact hp.not_ge hx.ge
  have hw : ω≤Full.psi (some 0) 1 := by
    calc
      ω = ω ^ (1 : Ord) := (opow_one ω).symm
      _ ≤ ω ^ x := opow_le_opow_right omega0_pos (by simpa only [zero_add] using (add_one_le_iff).2 hxpos)
      _ = _ := hx
  have h : (1 : Ord)<Full.omegaHorizon :=
    (show 1<marker 1 from marker_strict (by decide : 0<1)).trans
      ((Full.finite_lt_omegaMarker 1).trans Full.omegaMarker_lt_horizon)
  exact hw.trans_lt (Full.psi_strict h he)


noncomputable def paddedRank (a : Nat) : Ord :=
  if ha : valid a then ω + Full.value (decodeValid ⟨a,ha⟩).val else a

theorem paddedRankExact (a b : Nat) : paddedLT a b ↔ paddedRank a<paddedRank b := by
  by_cases ha : valid a <;> by_cases hb : valid b
  · have he := validCompare ⟨a,ha⟩ ⟨b,hb⟩
    simp only [paddedLT,paddedRank,ha,hb,ite_true,dite_true,true_and]
    exact he.trans (isNormal_add_right ω).strictMono.lt_iff_lt.symm
  · simp only [paddedLT,paddedRank,ha,hb,ite_true,dite_true,dite_false,false_and,false_iff]
    exact not_lt_of_ge ((natCast_lt_omega0 b).le.trans le_self_add)
  · simp only [paddedLT,paddedRank,ha,hb,ite_false,dite_true,dite_false,true_or,true_iff]
    exact (natCast_lt_omega0 a).trans_le le_self_add
  · simp [paddedLT,paddedRank,ha,hb]

theorem paddedRankBound (a : Nat) : paddedRank a<Full.fullBenchmark := by
  by_cases h : valid a
  · simp only [paddedRank,h,dite_true]
    exact (Full.psi_principal (some 0) Full.omegaHorizon).2 omega_lt_benchmark
      (Full.countable_lt (decodeValid ⟨a,h⟩))
  · simp only [paddedRank,h,dite_false]
    exact (natCast_lt_omega0 a).trans omega_lt_benchmark

theorem paddedRankInjective : Function.Injective paddedRank := by
  intro a b h
  by_cases ha : valid a <;> by_cases hb : valid b
  · simp only [paddedRank,ha,hb,dite_true] at h
    have hv := (isNormal_add_right ω).strictMono.injective h
    have hd : decodeValid ⟨a,ha⟩=decodeValid ⟨b,hb⟩ := Subtype.ext
      (Full.semantic_inj (Full.semantic_of_legal (decodeValid ⟨a,ha⟩).property.1)
        (Full.semantic_of_legal (decodeValid ⟨b,hb⟩).property.1) hv)
    exact congrArg Subtype.val ((encode_decode ⟨a,ha⟩).symm.trans
      ((congrArg encodeValid hd).trans (encode_decode ⟨b,hb⟩)))
  · exact False.elim ((paddedRankExact b a).mp (by simp [paddedLT,ha,hb]) |>.ne h.symm)
  · exact False.elim ((paddedRankExact a b).mp (by simp [paddedLT,ha,hb]) |>.ne h)
  · simpa [paddedRank,ha,hb] using h

instance paddedWellOrder : IsWellOrder Nat paddedLT where
  wf := Subrelation.wf (fun h=>(paddedRankExact _ _).mp h) (InvImage.wf paddedRank wellFounded_lt)
  trichotomous a b h₁ h₂ := by
    apply paddedRankInjective
    exact le_antisymm (le_of_not_gt fun h=>h₂ ((paddedRankExact _ _).mpr h))
      (le_of_not_gt fun h=>h₁ ((paddedRankExact _ _).mpr h))

noncomputable def paddedInto :
    paddedLT ↪r ((· < ·) : Full.fullBenchmark.ToType→Full.fullBenchmark.ToType→Prop) where
  toFun a := Ordinal.ToType.mk ⟨paddedRank a,paddedRankBound a⟩
  inj' a b h := paddedRankInjective (congrArg Subtype.val (Ordinal.ToType.mk.injective h))
  map_rel_iff' := by
    intro a b
    change Ordinal.ToType.mk (o:=Full.fullBenchmark) ⟨paddedRank a,paddedRankBound a⟩ <
      Ordinal.ToType.mk (o:=Full.fullBenchmark) ⟨paddedRank b,paddedRankBound b⟩ ↔ paddedLT a b
    rw [Ordinal.ToType.mk.lt_iff_lt]
    exact (paddedRankExact a b).symm

noncomputable def paddedFrom :
    ((· < ·) : Full.fullBenchmark.ToType→Full.fullBenchmark.ToType→Prop) ↪r paddedLT where
  toFun a := (encodeValid (Full.countableIso.symm a.toOrd)).val
  inj' a b h := by
    have he : encodeValid (Full.countableIso.symm a.toOrd) =
        encodeValid (Full.countableIso.symm b.toOrd) := Subtype.ext h
    have hh := congrArg decodeValid he
    simp only [decode_encode] at hh
    exact Ordinal.ToType.mk.symm.injective (Full.countableIso.symm.injective hh)
  map_rel_iff' := by
    intro a b
    let x := Full.countableIso.symm a.toOrd
    let y := Full.countableIso.symm b.toOrd
    change paddedLT (encodeValid x).val (encodeValid y).val ↔ a < b
    have hx := (encodeValid x).property
    have hy := (encodeValid y).property
    simp only [paddedLT,hx,hy,ite_true,true_and]
    rw [validCompare (encodeValid x) (encodeValid y),decode_encode,decode_encode]
    change ((Full.countableIso x).val < (Full.countableIso y).val) ↔ a < b
    simp only [x,y,Equiv.apply_symm_apply]
    exact Ordinal.ToType.mk.symm.lt_iff_lt

local instance : IsWellOrder Full.fullBenchmark.ToType (· < ·) := isWellOrder_lt

theorem paddedType : Ordinal.type paddedLT=Full.fullBenchmark := by
  apply le_antisymm
  · rw [←Ordinal.type_toType Full.fullBenchmark]
    exact paddedInto.ordinal_type_le
  · rw [←Ordinal.type_toType Full.fullBenchmark]
    exact paddedFrom.ordinal_type_le

#print axioms paddedRawExact
#print axioms paddedType
end ClassicalBuchholz.FullNumeric

namespace OrdinalAnalysisAdaptersBuchholzMathlib436
open OrdinalAnalysis OrdinalAnalysis.Adapters ClassicalBuchholz.FullNumeric
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent.Index

noncomputable def fullOrdinaryIso :
    Capability.Notation.OrderIsomorphism fullNotation.order (semanticInterval ClassicalBuchholz.Full.fullBenchmark) where
  forward := {
    embed := fun a=>ClassicalBuchholz.Full.countableIso (decodeValid a)
    injective := by
      intro a b h
      have e := ClassicalBuchholz.Full.countableIso.injective h
      exact (encode_decode a).symm.trans ((congrArg encodeValid e).trans (encode_decode b))
    exact := fun a b=>(validCompare a b).symm
  }
  inverse a := encodeValid (ClassicalBuchholz.Full.countableIso.symm a)
  leftInverse a := by
    change encodeValid (ClassicalBuchholz.Full.countableIso.symm (ClassicalBuchholz.Full.countableIso (decodeValid a)))=a
    rw [Equiv.symm_apply_apply]
    exact encode_decode a
  rightInverse a := by
    change ClassicalBuchholz.Full.countableIso (decodeValid (encodeValid (ClassicalBuchholz.Full.countableIso.symm a)))=a
    rw [decode_encode]
    exact ClassicalBuchholz.Full.countableIso.apply_symm_apply a

noncomputable instance fullProvidesOrdinaryIso : Provides fullProfile
    (fun N=>Capability.Notation.OrderIsomorphism N.order (semanticInterval ClassicalBuchholz.Full.fullBenchmark)) :=
  provide _ _ fullOrdinaryIso

#print axioms fullOrdinaryIso
end OrdinalAnalysisAdaptersBuchholzMathlib436
