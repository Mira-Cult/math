import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.RawOrdinaryValue
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralStrict
import OrdinalAnalysisAdaptersOrbitPositions436.CollapseCoherent
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz Generalized Ordinal
open scoped InitialSeg
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)
noncomputable section
variable {I : Index} {κ : Ord} [Fact (0<κ)] [Countable (Generalized.Index κ)]
variable (A : OrdinalTags I κ) (C : CoherentTags I)

def properRaw (a : TagCarrier (collapseIndex I)) (ha : a.val≠0) : RawCountable I :=
  ⟨uncode (a.val-1), by
    have h := a.property
    simp [collapseIndex,ha] at h
    exact h⟩

def rawCountableTag (a : RawCountable I) : TagCarrier (collapseIndex I) :=
  ⟨code a.val+1,by
    simp [collapseIndex,uncode_code,a.property.1,a.property.2]⟩

theorem properRaw_tag (a : RawCountable I) :
    properRaw (rawCountableTag a) (by simp [rawCountableTag])=a :=
  Subtype.ext (by simp [properRaw,rawCountableTag,uncode_code])

theorem rawCountableTag_proper (a : TagCarrier (collapseIndex I)) (ha : a.val≠0) :
    rawCountableTag (properRaw a ha)=a := Subtype.ext (by
      simp [rawCountableTag,properRaw,code_uncode]; omega)

noncomputable def collapseTo (a : TagCarrier (collapseIndex I)) :
    WithTop (benchmark κ).ToType :=
  if ha : a.val=0 then ⊤ else
    ((Ordinal.ToType.mk (rawOrdinalIso A C (properRaw a ha)) : (benchmark κ).ToType) :
      WithTop (benchmark κ).ToType)

theorem collapseTo_top (a : TagCarrier (collapseIndex I)) (ha : a.val=0) :
    collapseTo A C a=⊤ := by
  unfold collapseTo
  exact dite_eq_left ha

theorem collapseTo_below (a : TagCarrier (collapseIndex I)) (ha : a.val≠0) :
    collapseTo A C a=
      ((Ordinal.ToType.mk (rawOrdinalIso A C (properRaw a ha)) : (benchmark κ).ToType) :
        WithTop (benchmark κ).ToType) := by
  unfold collapseTo
  exact dite_eq_right ha

def collapseFrom (a : WithTop (benchmark κ).ToType) : TagCarrier (collapseIndex I) :=
  match a with
  | none => ⟨0,rfl⟩
  | some x => rawCountableTag ((rawOrdinalIso A C).symm x.toOrd)

noncomputable def collapseOrdinalEquiv :
    TagCarrier (collapseIndex I) ≃ WithTop (benchmark κ).ToType where
  toFun := collapseTo A C
  invFun := collapseFrom A C
  left_inv a := by
    by_cases ha : a.val=0
    · rw [collapseTo_top A C a ha]
      exact Subtype.ext ha.symm
    · rw [collapseTo_below A C a ha]
      change rawCountableTag ((rawOrdinalIso A C).symm
        (Ordinal.ToType.mk.symm (Ordinal.ToType.mk (rawOrdinalIso A C (properRaw a ha)))))=a
      rw [OrderIso.symm_apply_apply,Equiv.symm_apply_apply]
      exact rawCountableTag_proper a ha
  right_inv a := by
    cases a with
    | top => rfl
    | coe a =>
      change collapseTo A C (rawCountableTag ((rawOrdinalIso A C).symm a.toOrd)) = _
      have h : (rawCountableTag ((rawOrdinalIso A C).symm a.toOrd)).val≠0 := by simp [rawCountableTag]
      rw [collapseTo_below A C _ h,properRaw_tag,Equiv.apply_symm_apply]
      exact congrArg (fun z : (benchmark κ).ToType=>(z : WithTop (benchmark κ).ToType)) (Ordinal.ToType.mk.apply_symm_apply a)

theorem collapseEquivTop (a : TagCarrier (collapseIndex I)) (ha : a.val=0) :
    collapseOrdinalEquiv A C a=⊤ := collapseTo_top A C a ha

theorem collapseEquivBelow (a : TagCarrier (collapseIndex I)) (ha : a.val≠0) :
    collapseOrdinalEquiv A C a=
      ((Ordinal.ToType.mk (rawOrdinalIso A C (properRaw a ha)) : (benchmark κ).ToType) :
        WithTop (benchmark κ).ToType) := collapseTo_below A C a ha

theorem collapseOrdinal_compare (a b : TagCarrier (collapseIndex I)) :
    tagLT a b ↔ collapseOrdinalEquiv A C a<collapseOrdinalEquiv A C b := by
  by_cases ha : a.val=0 <;> by_cases hb : b.val=0
  · rw [collapseEquivTop A C a ha,collapseEquivTop A C b hb]
    simp [tagLT,collapseIndex,ha]
  · rw [collapseEquivTop A C a ha,collapseEquivBelow A C b hb]
    simp [tagLT,collapseIndex,ha]
  · rw [collapseEquivBelow A C a ha,collapseEquivTop A C b hb]
    simp [tagLT,collapseIndex,ha,hb]
  · change (if a.val=0 then false else if b.val=0 then true else
        rawBefore I (uncode (a.val-1)) (uncode (b.val-1)))=true ↔ _
    rw [ite_eq_right ha,ite_eq_right hb]
    change rawBefore I (properRaw a ha).val (properRaw b hb).val=true ↔
      collapseOrdinalEquiv A C a<collapseOrdinalEquiv A C b
    rw [collapseEquivBelow A C a ha,collapseEquivBelow A C b hb,WithTop.coe_lt_coe,Ordinal.ToType.mk.lt_iff_lt]
    exact rawOrdinal_before A C _ _

include A C in
theorem collapseOrdinalWO : IsWellOrder (TagCarrier (collapseIndex I)) tagLT where
  wf := Subrelation.wf (fun h=>(collapseOrdinal_compare A C _ _).mp h)
    (InvImage.wf (collapseOrdinalEquiv A C) wellFounded_lt)
  trichotomous a b h g := by
    apply (collapseOrdinalEquiv A C).injective
    exact le_antisymm (le_of_not_gt fun l=>g ((collapseOrdinal_compare A C _ _).mpr l))
      (le_of_not_gt fun l=>h ((collapseOrdinal_compare A C _ _).mpr l))

/-- The actual top of the decorated collapsed index is its ordinary
countable Buchholz value, not an externally assigned rank. -/
theorem collapseHeightExact :
    @tagHeight (collapseIndex I) (collapseOrdinalWO A C) (collapseGreatest I) =
      benchmark κ := by
  let : IsWellOrder (TagCarrier (collapseIndex I)) tagLT := collapseOrdinalWO A C
  let f : ((· < ·) : (benchmark κ).ToType→(benchmark κ).ToType→Prop) ≺i
      (@tagLT (collapseIndex I)) := {
    toFun := fun a => (collapseOrdinalEquiv A C).symm (a : WithTop (benchmark κ).ToType)
    inj' := by
      intro a b h
      exact Option.some.inj ((collapseOrdinalEquiv A C).symm.injective h)
    map_rel_iff' := by
      intro a b
      rw [collapseOrdinal_compare A C]
      change collapseOrdinalEquiv A C ((collapseOrdinalEquiv A C).symm (a : WithTop (benchmark κ).ToType)) <
        collapseOrdinalEquiv A C ((collapseOrdinalEquiv A C).symm (b : WithTop (benchmark κ).ToType)) ↔ a<b
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact WithTop.coe_lt_coe
    top := ⟨0,by simp [collapseIndex]⟩
    mem_range_iff_rel' := by
      intro b
      rw [collapseOrdinal_compare A C]
      change _ ↔ collapseOrdinalEquiv A C b < (⊤ : WithTop (benchmark κ).ToType)
      constructor
      · rintro ⟨j,rfl⟩
        change (collapseOrdinalEquiv A C ((collapseOrdinalEquiv A C).symm (j : WithTop (benchmark κ).ToType))) < _
        rw [Equiv.apply_symm_apply]
        exact WithTop.coe_lt_top _
      · intro h
        cases h' : collapseOrdinalEquiv A C b with
        | top =>
          rw [h'] at h
          exact False.elim (not_top_lt h)
        | coe j =>
          exact ⟨j,(collapseOrdinalEquiv A C).injective (by
            change collapseOrdinalEquiv A C ((collapseOrdinalEquiv A C).symm (j : WithTop (benchmark κ).ToType))=_
            rw [Equiv.apply_symm_apply,h'])⟩
  }
  have e := Ordinal.typein_top f
  change Ordinal.typein tagLT (⟨0,by simp [collapseIndex]⟩ : TagCarrier (collapseIndex I)) = _ at e
  rw [Ordinal.type_toType] at e
  exact e

#print axioms collapseOrdinalWO
#print axioms collapseHeightExact
end
end NativeLongAsk.OrderSemantic.OrbitPosition
