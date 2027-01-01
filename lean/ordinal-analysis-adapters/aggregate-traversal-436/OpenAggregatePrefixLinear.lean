import OpenTraversalRelativeTotal
import OpenAggregateRelativePrefix
import FiniteOrderAnalysis.HenkinBHLinearity

/-! The source relative prefix is strictly linear whenever its actual
atom relation is strictly linear; no accessibility premise is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinBHLinearity
noncomputable section
variable {B : Base}
local notation "L" => Aperture.PRA.lit
attribute [local irreducible] openStageTraversal

theorem linearFrom {R : Q B→Q B→Prop} {P : Q B→Prop}
    (irr : ∀ a,P a→¬R a a) (tri : ∀ a b,P a→P b→R a b∨a=b∨R b a)
    (trans : ∀ a b c,P a→P b→P c→R a b→R b c→R a c) : Linear R P :=
  ⟨irr,fun a b ha hb=>⟨tri a b ha hb,fun h=>irr a ha (trans a b a ha hb ha h.1 h.2)⟩,trans⟩

theorem linearEquiv {R : Q B→Q B→Prop} {P Q' : Q B→Prop}
    (h : Linear R P) (e:∀ a,P a↔Q' a) : Linear R Q' := h.mono (fun a ha=>(e a).mpr ha)

theorem singletonLinear {a : Q B} (irr : ¬RelLess a a) : Linear RelLess (fun b=>b=a) :=
  linearFrom (by intro b h;subst b;exact irr)
    (by intro b c hb hc;exact .inr (.inl (hb.trans hc.symm)))
    (by intro b c d hb hc hd lt;subst b;subst c;exact False.elim (irr lt))

theorem emptyLinear : Linear RelLess (fun _ : Q B=>False) :=
  linearFrom (fun _ h=>h.elim) (fun _ _ h=>h.elim) (fun _ _ _ h=>h.elim)

theorem bodyLinear {A : Q B→Prop} {g b : Nat} (av : UnaryVisible B A) (lin : Linear (fun a b=>lessM a b=O) A) :
    Linear RelLess (BodyPoint A g b) := by
  by_cases ex:∃ t,openStageTraversal g b=some t
  · obtain ⟨t,ht⟩:=ex
    have sub : ∀ a,BodyPoint A g b a→RelPoint A (L (tmCode t)) a := by
      rintro a ⟨u,hu,ha⟩
      rw [ht] at hu
      have e:=congrArg tmCode (Option.some.inj hu)
      exact e.symm ▸ ha
    apply Linear.mono (D:=RelPoint A (L (tmCode t))) _ sub
    apply linearFrom
    · exact fun a h=>relIrrefl av lin.1 h
    · exact fun a b ha hb=>relTri av (fun x y hx hy=>(lin.2.1 x y hx hy).1) ha hb
    · intro a b c ha hb hc ab bc
      exact (relTrans av lin.2.2 ⟨ha,hb,ab⟩ ⟨hb,hc,bc⟩).2.2
  · apply emptyLinear.mono
    rintro a ⟨t,ht,_⟩
    exact ex ⟨t,ht⟩

def LexCarrier (wrap : Q B→Q B→Q B) (K : Q B→Prop) (F : Q B→Q B→Prop) (a : Q B) :=
  ∃ i u,K i∧F i u∧a=wrap i u

theorem lexCarrierLinear (wrap : Q B→Q B→Q B) (K : Q B→Prop) (F : Q B→Q B→Prop)
    (hf : ∀ i,K i→Linear RelLess (F i))
    (cmp : ∀ i j u v,K i→K j→
      (RelLess (wrap i u) (wrap j v)↔i<j∨(i=j∧RelLess u v))) :
    Linear RelLess (LexCarrier wrap K F) := by
  apply linearFrom
  · rintro a ⟨i,u,hi,hu,rfl⟩ h
    rcases (cmp _ _ _ _ hi hi).mp h with h|⟨_,h⟩
    · exact (not_le.mpr h) (le_refl _)
    · exact (hf i hi).1 u hu h
  · rintro a b ⟨i,u,hi,hu,rfl⟩ ⟨j,v,hj,hv,rfl⟩
    rcases sourceNatTri i j with lt|e|lt
    · exact .inl ((cmp _ _ _ _ hi hj).mpr (.inl lt))
    · subst j
      rcases ((hf i hi).2.1 u v hu hv).1 with lt|e|lt
      · exact .inl ((cmp _ _ _ _ hi hi).mpr (.inr ⟨rfl,lt⟩))
      · exact .inr (.inl (congrArg (wrap i) e))
      · exact .inr (.inr ((cmp _ _ _ _ hi hi).mpr (.inr ⟨rfl,lt⟩)))
    · exact .inr (.inr ((cmp _ _ _ _ hj hi).mpr (.inl lt)))
  · rintro a b c ⟨i,u,hi,hu,rfl⟩ ⟨j,v,hj,hv,rfl⟩ ⟨k,w,hk,hw,rfl⟩ ab bc
    apply (cmp _ _ _ _ hi hk).mpr
    rcases (cmp _ _ _ _ hi hj).mp ab with lt|⟨e,lt⟩ <;>
      rcases (cmp _ _ _ _ hj hk).mp bc with lt'|⟨e',lt'⟩
    · exact .inl (lt_trans lt lt')
    · exact .inl (e' ▸ lt)
    · exact .inl (e.symm ▸ lt')
    · subst j;subst k
      exact .inr ⟨rfl,(hf i hi).2.2 u v w hu hv hw lt lt'⟩

theorem blockLinear {A : Q B→Prop} {g b : Nat} (h : Linear RelLess (BodyPoint A g b)) : Linear RelLess (BlockPoint A g b) := by
  let K (i : Q B) := i=Z∨i=O
  let F (i u : Q B) := (i=Z∧BodyPoint A g b u)∨(i=O∧u=Z)
  have hf (i : Q B) (hi : K i) : Linear RelLess (F i) := by
    rcases hi with rfl|rfl
    · exact h.mono (fun _ e=>e.elim And.right (fun e=>False.elim (Equations.nz _ e.1.symm)))
    · exact (singletonLinear (fun h=>h ((relativeUnit _ _).1)) |> fun h=>h.mono
        (fun _ e=>e.elim (fun e=>False.elim (Equations.nz _ e.1)) And.right))
  apply linearEquiv (lexCarrierLinear mkAddress K F hf (fun _ _ _ _ hi hj=>sumLexBy _ _ _ _ hi hj))
  intro a
  constructor
  · rintro ⟨i,u,_,⟨rfl,h⟩|⟨rfl,rfl⟩,rfl⟩
    · exact .inl ⟨u,rfl,h⟩
    · exact .inr rfl
  · rintro (⟨u,rfl,h⟩|rfl)
    · exact ⟨Z,u,.inl rfl,.inl ⟨rfl,h⟩,rfl⟩
    · exact ⟨O,Z,.inr rfl,.inr ⟨rfl,rfl⟩,rfl⟩

theorem baseLinear : Linear RelLess (BasePoint (B:=B)) := by
  apply linearEquiv (lexCarrierLinear (mkBinaryAddress (L 5)) (fun i=>parity i=O)
    (fun _ u=>u=Z) (fun _ _=>singletonLinear (fun h=>h ((relativeUnit _ _).1)))
    (fun _ _ _ _ hi hj=>relIndexLex _ _ _ _ hi hj))
  intro a
  constructor
  · rintro ⟨i,u,hi,rfl,rfl⟩;exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩;exact ⟨i,Z,hi,rfl,rfl⟩

theorem rightLinear {A : Q B→Prop} {g n : Nat} (h : ∀ b≤n,Linear RelLess (BlockPoint A g b)) :
    Linear RelLess (RightPoint A g n) := by
  let K (i : Q B) := parity i=O
  let F (i u : Q B) := ∃ b≤n,half i=L b∧BlockPoint A g b u
  have hf (i : Q B) (_ : K i) : Linear RelLess (F i) := by
    by_cases ex:∃ b≤n,half i=L b
    · obtain ⟨b,hb,eb⟩:=ex
      apply (h b hb).mono
      rintro u ⟨d,hd,ed,hu⟩
      have e:=Packed.litInjective d b (ed.symm.trans eb)
      exact e ▸ hu
    · apply emptyLinear.mono
      rintro u ⟨b,hb,eb,_⟩
      exact ex ⟨b,hb,eb⟩
  apply linearEquiv (lexCarrierLinear (mkBinaryAddress (L 5)) K F hf (fun _ _ _ _ hi hj=>relIndexLex _ _ _ _ hi hj))
  intro a
  constructor
  · rintro ⟨i,u,hi,⟨b,hb,eb,hu⟩,rfl⟩
    exact ⟨i,u,b,hb,eb,hi,rfl,hu⟩
  · rintro ⟨i,u,b,hb,eb,hi,rfl,hu⟩
    exact ⟨i,u,hi,⟨b,hb,eb,hu⟩,rfl⟩

theorem prefixLinear {A : Q B→Prop} {g n : Nat} (av : UnaryVisible B A) (lin : Linear (fun a b=>lessM a b=O) A) :
    Linear RelLess (PrefixPoint A g n) := by
  let K (i : Q B) := i=Z∨i=O
  let F (i u : Q B) := (i=Z∧BasePoint u)∨(i=O∧RightPoint A g n u)
  have hf (i : Q B) (hi : K i) : Linear RelLess (F i) := by
    rcases hi with rfl|rfl
    · exact baseLinear.mono (fun _ e=>e.elim And.right (fun e=>False.elim (Equations.nz _ e.1.symm)))
    · exact (rightLinear (fun _ _=>blockLinear (bodyLinear av lin))).mono
        (fun _ e=>e.elim (fun e=>False.elim (Equations.nz _ e.1)) And.right)
  apply linearEquiv (lexCarrierLinear mkAddress K F hf (fun _ _ _ _ hi hj=>sumLexBy _ _ _ _ hi hj))
  intro a
  constructor
  · rintro ⟨i,u,_,⟨rfl,h⟩|⟨rfl,h⟩,rfl⟩
    · exact .inl ⟨u,rfl,h⟩
    · exact .inr ⟨u,rfl,h⟩
  · rintro (⟨u,rfl,h⟩|⟨u,rfl,h⟩)
    · exact ⟨Z,u,.inl rfl,.inl ⟨rfl,h⟩,rfl⟩
    · exact ⟨O,u,.inr rfl,.inr ⟨rfl,h⟩,rfl⟩

#print axioms prefixLinear
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
