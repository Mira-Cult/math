import NativeChurchCanonical
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem tmTySubCaseView (R : X → Prop) (s a b d : X) (c : LCase)
    (hc : c ∈ tmTySubCases)
    (hg : ∀ g ∈ c.guards, LG.holdsModel (task8 4 a b s d Z Z Z) g)
    (he : ∀ es ∈ c.children, R (packN (es.map (fun t => at1 t.compile (task8 4 a b s d Z Z Z))))) :
    (tagN a = lit 0 ∧ tagN b = lit 0 ∧ l a = l b) ∨
    (tagN a = lit 1 ∧ tagN b = lit 1 ∧ R (task8 1 (l a) (l b) s d Z Z Z) ∧ R (task8 4 (l (r a)) (l (r b)) s d Z Z Z)) ∨
    (tagN a = lit 2 ∧ tagN b = lit 2 ∧ R (task8 4 (l a) (l b) s d Z Z Z) ∧ R (task8 4 (l (r a)) (l (r b)) s d Z Z Z)) ∨
    (tagN a = lit 3 ∧ tagN b = lit 3 ∧ l a = l b ∧ R (task8 4 (l (r a)) (l (r b)) s (S d) Z Z Z)) ∨
    (tagN a = lit 4 ∧ tagN b = lit 4 ∧ R (task8 4 (l a) (l b) s d Z Z Z) ∧ R (task8 1 (l (r a)) (l (r b)) s d Z Z Z)) ∨
    (tagN a = lit 5 ∧ tagN b = lit 5 ∧ R (task8 4 (l a) (l b) s d Z Z Z)) := by
  simp [tmTySubCases,matching] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task8_guards
  · have hidx := hg.2.2.2 _ rfl
    task8_guards
    exact .inl ⟨hg.2.1,hg.2.2.1,hidx⟩
  · have h1 := he _ List.mem_cons_self
    have h2 := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tySu,tmTySu,mk,List.map_cons,List.map_nil] at h1 h2
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inl ⟨hg.2.1,hout,h1,h2⟩)
  · have h1 := he _ List.mem_cons_self
    have h2 := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tmTySu,mk,List.map_cons,List.map_nil] at h1 h2
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inl ⟨hg.2.1,hout,h1,h2⟩))
  · have h1 := he _ List.mem_cons_self
    simp only [tmTySu,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    rw [show (lit 1:X)=S Z from rfl,addS,addZ] at h1
    have hout := hg.2.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inl ⟨hg.2.1,hg.2.2.1,hout,h1⟩)))
  · have h1 := he _ List.mem_cons_self
    have h2 := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tmTySu,tySu,mk,List.map_cons,List.map_nil] at h1 h2
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inr (.inl ⟨hg.2.1,hout,h1,h2⟩))))
  · have h1 := he _ List.mem_cons_self
    simp only [tmTySu,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inr (.inr ⟨hg.2.1,hout,h1⟩))))

end NativeLongAsk.FinitePlan.Numeric
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem tmTySubView (s a b d : Q B) (h : TmTySubN s a b d) :
    (tagN a = Aperture.PRA.lit 0 ∧ tagN b = Aperture.PRA.lit 0 ∧ l a = l b) ∨
    (tagN a = Aperture.PRA.lit 1 ∧ tagN b = Aperture.PRA.lit 1 ∧ TySubN s (l a) (l b) d ∧ TmTySubN s (l (r a)) (l (r b)) d) ∨
    (tagN a = Aperture.PRA.lit 2 ∧ tagN b = Aperture.PRA.lit 2 ∧ TmTySubN s (l a) (l b) d ∧ TmTySubN s (l (r a)) (l (r b)) d) ∨
    (tagN a = Aperture.PRA.lit 3 ∧ tagN b = Aperture.PRA.lit 3 ∧ l a = l b ∧ TmTySubN s (l (r a)) (l (r b)) (Aperture.PRA.S d)) ∨
    (tagN a = Aperture.PRA.lit 4 ∧ tagN b = Aperture.PRA.lit 4 ∧ TmTySubN s (l a) (l b) d ∧ TySubN s (l (r a)) (l (r b)) d) ∨
    (tagN a = Aperture.PRA.lit 5 ∧ tagN b = Aperture.PRA.lit 5 ∧ TmTySubN s (l a) (l b) d) := by
  obtain ⟨c,hc,hg,he⟩ := taskInvert _ h
  exact tmTySubCaseView (TaskValid (B:=B)) s a b d c (caseGroup8 4 _ _ _ _ _ _ _ c hc hg) hg he

#print axioms tmTySubView
end
end NativeLongAsk.FinitePlan.Numeric
