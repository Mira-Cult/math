import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.RawTagRanks
import OrdinalAnalysisAdaptersOrbitPositions436.PrependOneCoherent
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Ordinal
noncomputable section
variable {I : Index} (C : CoherentTags I) (e : Encoding I) (G : GreatestTag I)
variable [IsWellOrder (TagCarrier I) (@tagLT I)]

abbrev OneThen (α : Type) := Sum _root_.Unit α
abbrev oneLess : _root_.Unit→_root_.Unit→Prop := fun _ _=>False
instance oneWellOrder : IsWellOrder _root_.Unit oneLess where
  wf := ⟨fun a=>Acc.intro a (fun _ h=>False.elim h)⟩
  trichotomous _ _ _ _ := Subsingleton.elim _ _

def prependMap : OneThen (TagCarrier I) → TagCarrier (prependIndex I)
  | .inl _ => ⟨newBottom,newBottomValid I⟩
  | .inr a => ⟨shiftTag I a.val,shiftValid a.property⟩

theorem prependMap_injective : Function.Injective (prependMap (I:=I)) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => exact False.elim (newBottomNotImage I b.val (congrArg Subtype.val h))
  | inr a =>
    cases b with
    | inl b => exact False.elim (newBottomNotImage I a.val (congrArg Subtype.val h).symm)
    | inr b => exact congrArg Sum.inr (Subtype.ext (shiftInj I (congrArg Subtype.val h)))

include C in
theorem prependMap_surjective : Function.Surjective (prependMap (I:=I)) := by
  intro a
  rcases prependValidCases C a.val a.property with h|⟨b,hb,h⟩
  · exact ⟨.inl (),Subtype.ext h.symm⟩
  · exact ⟨.inr ⟨b,hb⟩,Subtype.ext h.symm⟩

noncomputable def prependIso : OneThen (TagCarrier I) ≃ TagCarrier (prependIndex I) :=
  Equiv.ofBijective prependMap ⟨prependMap_injective,prependMap_surjective C⟩

include C e in
theorem prependMap_exact (a b : OneThen (TagCarrier I)) :
    tagLT (prependMap a) (prependMap b) ↔ Sum.Lex oneLess (@tagLT I) a b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      constructor
      · intro h
        have h' := tagIrrefl (sumEncoding oneEncoding e) (newBottomValid I)
        exact False.elim (h' h)
      · intro h; cases h with | inl h=>exact False.elim h
    | inr b =>
      exact ⟨fun _=>Sum.Lex.sep _ _,fun _=>newBottomBefore I b.val⟩
  | inr a =>
    cases b with
    | inl b =>
      constructor
      · intro h
        have h':(prependIndex I).before (shiftTag I a.val) newBottom=false:=shiftNotBeforeBottom I _
        exact False.elim (Bool.false_ne_true (h' ▸ h))
      · intro h; cases h
    | inr b =>
      constructor
      · intro h
        apply Sum.Lex.inr
        change (prependIndex I).before (shiftTag I a.val) (shiftTag I b.val)=true at h
        change I.before a.val b.val=true
        rwa [shiftBefore C e a.property b.property] at h
      · intro h
        cases h with
        | inr h=>
          change (prependIndex I).before (shiftTag I a.val) (shiftTag I b.val)=true
          rw [shiftBefore C e a.property b.property]
          exact h

include C e in
theorem prependWO : IsWellOrder (TagCarrier (prependIndex I)) tagLT where
  wf := by
    apply Subrelation.wf _ (InvImage.wf (prependIso C).symm (Sum.lex_wf (IsWellOrder.wf (r:=oneLess)) (IsWellOrder.wf (r:=@tagLT I))))
    intro a b h
    apply (prependMap_exact C e _ _).mp
    change tagLT (prependIso C ((prependIso C).symm a)) (prependIso C ((prependIso C).symm b))
    simpa only [Equiv.apply_symm_apply] using h
  trichotomous a b h g := by
    rcases tagTotal (sumEncoding oneEncoding e) a b with l|eq|r
    · exact False.elim (h l)
    · exact eq
    · exact False.elim (g r)

def prependProper : OneThen {x : TagCarrier I // tagLT x ⟨I.top,G.valid⟩} →
    {x : TagCarrier (prependIndex I) // tagLT x ⟨(prependIndex I).top,(prependGreatest C e G).valid⟩}
  | .inl _=>⟨prependMap (.inl ()),by
    change (prependIndex I).before newBottom (prependIndex I).top=true
    rw [prependTopEq]
    exact newBottomBefore _ _⟩
  | .inr x=>⟨prependMap (.inr x.val),by
    change (prependIndex I).before (shiftTag I x.val.val) (prependIndex I).top=true
    rw [prependTopEq,shiftBefore C e x.val.property G.valid]
    exact x.property⟩

theorem prependProper_inj : Function.Injective (prependProper C e G) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b=>rfl
    | inr b=>exact False.elim (newBottomNotImage I b.val.val (congrArg (fun x=>x.val.val) h))
  | inr a =>
    cases b with
    | inl b=>exact False.elim (newBottomNotImage I a.val.val (congrArg (fun x=>x.val.val) h).symm)
    | inr b=>exact congrArg Sum.inr (Subtype.ext (Subtype.ext (shiftInj I (congrArg (fun x=>x.val.val) h))))

theorem prependProper_surj : Function.Surjective (prependProper C e G) := by
  intro a
  rcases prependValidCases C a.val.val a.val.property with h|⟨b,hb,h⟩
  · exact ⟨.inl (),Subtype.ext (Subtype.ext h.symm)⟩
  · have l := a.property
    change (prependIndex I).before a.val.val (prependIndex I).top=true at l
    rw [h,prependTopEq,shiftBefore C e hb G.valid] at l
    exact ⟨.inr ⟨⟨b,hb⟩,l⟩,Subtype.ext (Subtype.ext h.symm)⟩

noncomputable def prependProperIso :
    Sum.Lex oneLess (Subrel (@tagLT I) (fun x=>tagLT x ⟨I.top,G.valid⟩)) ≃r
      Subrel (@tagLT (prependIndex I))
        (fun x=>tagLT x ⟨(prependIndex I).top,(prependGreatest C e G).valid⟩) where
  toEquiv:=Equiv.ofBijective (prependProper C e G) ⟨prependProper_inj C e G,prependProper_surj C e G⟩
  map_rel_iff' := by
    intro a b
    cases a <;> cases b
    · constructor
      · intro h
        exact False.elim (tagIrrefl (sumEncoding oneEncoding e) (newBottomValid I) h)
      · intro h;cases h with | inl h=>exact False.elim h
    · exact ⟨fun _=>Sum.Lex.sep _ _,fun _=>newBottomBefore _ _⟩
    · constructor
      · rename_i a b
        intro h
        change (prependIndex I).before (shiftTag I a.val.val) newBottom=true at h
        rw [shiftNotBeforeBottom] at h
        contradiction
      · intro h;cases h
    · constructor
      · rename_i a b
        intro h
        apply Sum.Lex.inr
        change (prependIndex I).before (shiftTag I a.val.val) (shiftTag I b.val.val)=true at h
        change I.before a.val.val b.val.val=true
        rwa [shiftBefore C e a.val.property b.val.property] at h
      · rename_i a b
        intro h
        cases h with
        | inr h=>
          change (prependIndex I).before (shiftTag I a.val.val) (shiftTag I b.val.val)=true
          rw [shiftBefore C e a.val.property b.val.property]
          exact h

theorem prependHeightExact :
    @tagHeight (prependIndex I) (prependWO C e) (prependGreatest C e G)=1+tagHeight G := by
  letI := prependWO C e
  change Ordinal.type (Subrel (@tagLT (prependIndex I)) (fun x=>tagLT x ⟨(prependIndex I).top,(prependGreatest C e G).valid⟩)) =
    1+Ordinal.type (Subrel (@tagLT I) (fun x=>tagLT x ⟨I.top,G.valid⟩))
  rw [←(prependProperIso C e G).ordinalType_congr,Ordinal.type_sum_lex]
  congr 1

#print axioms prependWO
#print axioms prependHeightExact
end
end NativeLongAsk.OrderSemantic.OrbitPosition
