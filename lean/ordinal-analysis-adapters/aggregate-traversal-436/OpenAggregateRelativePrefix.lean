import OpenTraversalRelativeStage
import OpenTraversalModelLabel

/-! The entire finite independent prefix: initial omega block, stage
bodies, separators. Its actual relative order is source-well-founded
under the supplied atom order. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}
attribute [local irreducible] openStageTraversal
local notation "L" => Aperture.PRA.lit
local notation "tag" => ModelAddress.tag

def BodyPoint (A : Q B→Prop) (g b : Nat) (a : Q B) : Prop :=
  ∃ t,openStageTraversal g b=some t∧RelPoint A (L (tmCode t)) a

def BlockPoint (A : Q B→Prop) (g b : Nat) (a : Q B) : Prop :=
  (∃ v,a=mkAddress Z v∧BodyPoint A g b v)∨a=mkAddress O Z

def BasePoint (a : Q B) : Prop := ∃ i,parity i=O∧a=mkBinaryAddress (L 5) i Z

def RightPoint (A : Q B→Prop) (g n : Nat) (a : Q B) : Prop :=
  ∃ i v b,b≤n∧half i=L b∧parity i=O∧a=mkBinaryAddress (L 5) i v∧BlockPoint A g b v

def PrefixPoint (A : Q B→Prop) (g n : Nat) (a : Q B) : Prop :=
  (∃ v,a=mkAddress Z v∧BasePoint v)∨
  ∃ v,a=mkAddress O v∧RightPoint A g n v

def PointOrder (P : Q B→Prop) (a b : Q B) := P a∧P b∧RelLess a b

theorem bodyNoBad {g b : Nat} (M : Henkin (g+2)) (A : Q (NativeQuery.GradeTypingBridge.modelBase M)→Prop)
    (av : UnaryVisible (NativeQuery.GradeTypingBridge.modelBase M) A)
    (atr : AtomTrans A) (air : AtomIrrefl A)
    (awf : NoBad (NativeQuery.GradeTypingBridge.modelBase M) (fun a b=>A a∧A b∧lessM a b=O)) :
    NoBad (NativeQuery.GradeTypingBridge.modelBase M) (PointOrder (BodyPoint A g b)) := by
  by_cases ex : ∃ t,openStageTraversal g b=some t
  · obtain ⟨t,ht⟩:=ex
    apply NoBad.mono (relativeStageNoBad ht M A av atr air awf)
    rintro a b ⟨⟨u,hu,ha⟩,⟨v,hv,hb⟩,lt⟩
    rw [ht] at hu hv
    have e := Option.some.inj hu
    have f := Option.some.inj hv
    have eu : tmCode t=tmCode u := congrArg tmCode e
    have ev : tmCode t=tmCode v := congrArg tmCode f
    exact ⟨eu.symm ▸ ha,ev.symm ▸ hb,lt⟩
  · rintro ⟨C,⟨x,hx⟩,steps⟩
    obtain ⟨y,hy,h⟩:=steps x hx
    obtain ⟨t,ht,_⟩:=h.1
    exact ex ⟨t,ht⟩

theorem emptyNoBad : NoBad B (fun _ _=>False) := by
  rintro ⟨A,⟨x,hx⟩,steps⟩
  obtain ⟨_,_,h⟩:=steps x hx
  exact h

theorem blockNoBad {A : Q B→Prop} {g b : Nat}
    (h : NoBad B (PointOrder (BodyPoint A g b))) :
    NoBad B (PointOrder (BlockPoint A g b)) := by
  let fiber (i : Q B) (a c : Q B) := i=Z∧PointOrder (BodyPoint A g b) a c
  have hf (i : Q B) : NoBad B (fiber i) := NoBad.mono h (fun _ _ h=>h.2)
  apply NoBad.mono (dependentLexMapNoBad (u:=tag) (v:=payload) tagVisible payloadVisible (natNoBad B) hf)
  intro a c h
  rcases h.1 with ⟨u,rfl,hu⟩|rfl <;> rcases h.2.1 with ⟨v,rfl,hv⟩|rfl
  · rw [mkAddressTag,mkAddressTag,mkAddressPayload,mkAddressPayload]
    exact .inr ⟨rfl,rfl,hu,hv,by simpa only [RelLess,relativeLeft] using h.2.2⟩
  · rw [mkAddressTag,mkAddressTag]
    exact .inl ((praLtBridge _ _).mp (leR _))
  · exact False.elim (h.2.2 (reverseCross _ _))
  · exact False.elim (h.2.2 ((relativeRight _ _ _).trans (relativeUnit _ _).1))

theorem baseNoBad : NoBad B (PointOrder BasePoint) := by
  apply NoBad.mono (dependentLexMapNoBad (u:=child0) (v:=child1) child0Visible child1Visible
    (natNoBad B) (fun _=>emptyNoBad))
  rintro a b ⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,lt⟩
  rw [relIndexLex _ _ _ _ hi hj] at lt
  rcases lt with lt|⟨_,h⟩
  · rw [mkBinaryLeft,mkBinaryLeft]
    exact .inl lt
  · exact False.elim (h (relativeUnit _ _).1)

theorem rightNoBad {A : Q B→Prop} {g n : Nat} (h : ∀ b≤n,NoBad B (PointOrder (BlockPoint A g b))) :
    NoBad B (PointOrder (RightPoint A g n)) := by
  let fiber (i : Q B) (a c : Q B) := ∃ b≤n,half i=L b∧PointOrder (BlockPoint A g b) a c
  have hf (i : Q B) : NoBad B (fiber i) := by
    by_cases ex : ∃ b≤n,half i=L b
    · obtain ⟨b,hb,eb⟩:=ex
      apply NoBad.mono (h b hb)
      rintro a c ⟨d,hd,ed,h⟩
      have eq := Packed.litInjective d b (ed.symm.trans eb)
      exact eq ▸ h
    · rintro ⟨C,⟨x,hx⟩,steps⟩
      obtain ⟨_,_,b,hb,eb,_⟩:=steps x hx
      exact ex ⟨b,hb,eb⟩
  apply NoBad.mono (dependentLexMapNoBad (u:=child0) (v:=child1) child0Visible child1Visible (natNoBad B) hf)
  rintro a c ⟨⟨i,u,b,hb,eb,hi,rfl,hu⟩,⟨j,v,d,hd,ed,hj,rfl,hv⟩,lt⟩
  rw [relIndexLex _ _ _ _ hi hj] at lt
  rw [mkBinaryLeft,mkBinaryLeft,mkBinaryRight,mkBinaryRight]
  rcases lt with lt|⟨eq,lt⟩
  · exact .inl lt
  · have bd : b=d := Packed.litInjective b d (eb.symm.trans ((congrArg half eq).trans ed))
    subst d
    exact .inr ⟨eq,b,hb,eq ▸ eb,hu,hv,lt⟩

theorem prefixNoBad {A : Q B→Prop} {g n : Nat}
    (h : ∀ b≤n,NoBad B (PointOrder (BlockPoint A g b))) :
    NoBad B (PointOrder (PrefixPoint A g n)) := by
  let fiber (i : Q B) (a c : Q B) :=
    (i=Z∧PointOrder BasePoint a c)∨(i=O∧PointOrder (RightPoint A g n) a c)
  have hf (i : Q B) : NoBad B (fiber i) := by
    by_cases he:i=Z
    · apply NoBad.mono baseNoBad
      intro a b h
      rcases h with h|h
      · exact h.2
      · exact False.elim (Equations.nz _ (h.1.symm.trans he))
    · apply NoBad.mono (rightNoBad h)
      rintro a b (h|h)
      · exact False.elim (he h.1)
      · exact h.2
  apply NoBad.mono (dependentLexMapNoBad (u:=tag) (v:=payload) tagVisible payloadVisible (natNoBad B) hf)
  intro a c h
  rcases h.1 with ⟨u,rfl,hu⟩|⟨u,rfl,hu⟩ <;> rcases h.2.1 with ⟨v,rfl,hv⟩|⟨v,rfl,hv⟩
  · rw [mkAddressTag,mkAddressTag,mkAddressPayload,mkAddressPayload]
    exact .inr ⟨rfl,.inl ⟨rfl,hu,hv,by simpa only [RelLess,relativeLeft] using h.2.2⟩⟩
  · rw [mkAddressTag,mkAddressTag]
    exact .inl ((praLtBridge _ _).mp (leR _))
  · exact False.elim (h.2.2 (reverseCross u v))
  · rw [mkAddressTag,mkAddressTag,mkAddressPayload,mkAddressPayload]
    exact .inr ⟨rfl,.inr ⟨rfl,hu,hv,by simpa only [RelLess,relativeRight] using h.2.2⟩⟩

theorem relativePrefixNoBad {g n : Nat} (M : Henkin (g+2)) (A : Q (NativeQuery.GradeTypingBridge.modelBase M)→Prop)
    (av : UnaryVisible (NativeQuery.GradeTypingBridge.modelBase M) A)
    (atr : AtomTrans A) (air : AtomIrrefl A)
    (awf : NoBad (NativeQuery.GradeTypingBridge.modelBase M) (fun a b=>A a∧A b∧lessM a b=O)) :
    NoBad (NativeQuery.GradeTypingBridge.modelBase M) (PointOrder (PrefixPoint A g n)) :=
  prefixNoBad (fun _b _=>blockNoBad (bodyNoBad M A av atr air awf))

#print axioms relativePrefixNoBad
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
