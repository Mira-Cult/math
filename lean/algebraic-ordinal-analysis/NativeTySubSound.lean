import NativeTmTySubSound
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem tySubCaseView (R : X → Prop) (s a b d : X) (c : LCase)
    (hc : c ∈ tySubCases)
    (hg : ∀ g ∈ c.guards, LG.holdsModel (task8 1 a b s d Z Z Z) g)
    (he : ∀ es ∈ c.children, R (packN (es.map (fun t => at1 t.compile (task8 1 a b s d Z Z Z))))) :
    (tagN a = lit 0 ∧ half (l a) <ₚ d ∧ tagN b = lit 0 ∧ half (l b) = half (l a)) ∨
    (tagN a = lit 0 ∧ half (l a) = d ∧ R (task8 0 s b Z Z d Z Z)) ∨
    (tagN a = lit 0 ∧ d <ₚ half (l a) ∧ tagN b = lit 0 ∧ half (l b) = P (half (l a))) ∨
    (∃ k : Nat, (k=1 ∨ k=4) ∧ tagN a = lit k ∧ tagN b = lit k ∧
      R (task8 1 (l a) (l b) s d Z Z Z) ∧ R (task8 1 (l (r a)) (l (r b)) s d Z Z Z)) ∨
    (∃ k : Nat, (k=2 ∨ k=3) ∧ tagN a = lit k ∧ tagN b = lit k ∧ l a = l b ∧
      R (task8 1 (l (r a)) (l (r b)) s (S d) Z Z Z)) := by
  simp [tySubCases,matching,atVar] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task8_guards
  · have hidx := hg.2.2.2.2 _ rfl
    task8_guards
    exact .inl ⟨hg.2.1,hg.2.2.1,hg.2.2.2.1,hidx⟩
  · have h1 := he _ List.mem_cons_self
    simp only [tySh,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    have hidx := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inl ⟨hg.2.1,hidx,h1⟩)
  · have hidx := hg.2.2.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inl ⟨hg.2.1,hg.2.2.1,hg.2.2.2.1,hidx⟩))
  · have h1 := he _ List.mem_cons_self
    have h2 := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tySu,mk,List.map_cons,List.map_nil] at h1 h2
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inl ⟨1,.inl rfl,hg.2.1,hout,h1,h2⟩)))
  · have h1 := he _ List.mem_cons_self
    simp only [tySu,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    rw [show (lit 1:X)=S Z from rfl,addS,addZ] at h1
    have hout := hg.2.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inr ⟨2,.inl rfl,hg.2.1,hg.2.2.1,hout,h1⟩)))
  · have h1 := he _ List.mem_cons_self
    simp only [tySu,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    rw [show (lit 1:X)=S Z from rfl,addS,addZ] at h1
    have hout := hg.2.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inr ⟨3,.inr rfl,hg.2.1,hg.2.2.1,hout,h1⟩)))
  · have h1 := he _ List.mem_cons_self
    have h2 := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tySu,mk,List.map_cons,List.map_nil] at h1 h2
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inl ⟨4,.inr rfl,hg.2.1,hout,h1,h2⟩)))

end NativeLongAsk.FinitePlan.Numeric
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem tySubView (s a b d : Q B) (h : TySubN s a b d) :
    (tagN a = Aperture.PRA.lit 0 ∧ half (l a) <ₚ d ∧ tagN b = Aperture.PRA.lit 0 ∧ half (l b) = half (l a)) ∨
    (tagN a = Aperture.PRA.lit 0 ∧ half (l a) = d ∧ TyShiftN s b Aperture.PRA.Z d) ∨
    (tagN a = Aperture.PRA.lit 0 ∧ d <ₚ half (l a) ∧ tagN b = Aperture.PRA.lit 0 ∧ half (l b) = Aperture.PRA.P (half (l a))) ∨
    (∃ k : Nat, (k=1 ∨ k=4) ∧ tagN a = Aperture.PRA.lit k ∧ tagN b = Aperture.PRA.lit k ∧
      TySubN s (l a) (l b) d ∧ TySubN s (l (r a)) (l (r b)) d) ∨
    (∃ k : Nat, (k=2 ∨ k=3) ∧ tagN a = Aperture.PRA.lit k ∧ tagN b = Aperture.PRA.lit k ∧ l a = l b ∧
      TySubN s (l (r a)) (l (r b)) (Aperture.PRA.S d)) := by
  obtain ⟨c,hc,hg,he⟩ := taskInvert _ h
  exact tySubCaseView (TaskValid (B:=B)) s a b d c (caseGroup8 1 _ _ _ _ _ _ _ c hc hg) hg he

#print axioms tySubView
end
end NativeLongAsk.FinitePlan.Numeric
