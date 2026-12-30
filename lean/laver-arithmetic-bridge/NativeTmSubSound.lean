import NativeTmSub
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem tmSubCaseView (R : X → Prop) (s a b d e : X) (c : LCase)
    (hc : c ∈ tmSubCases)
    (hg : ∀ g ∈ c.guards, LG.holdsModel (task8 3 a b s d Z e Z) g)
    (he : ∀ es ∈ c.children, R (packN (es.map (fun t => at1 t.compile (task8 3 a b s d Z e Z))))) :
    (tagN a = lit 0 ∧ half (l a) <ₚ d ∧ tagN b = lit 0 ∧ half (l b) = half (l a)) ∨
    (tagN a = lit 0 ∧ half (l a) = d ∧ R (task8 2 s b Z Z d Z e)) ∨
    (tagN a = lit 0 ∧ d <ₚ half (l a) ∧ tagN b = lit 0 ∧ half (l b) = P (half (l a))) ∨
    (tagN a = lit 1 ∧ tagN b = lit 1 ∧ l a = l b ∧ R (task8 3 (l (r a)) (l (r b)) s (S d) Z e Z)) ∨
    (tagN a = lit 2 ∧ tagN b = lit 2 ∧ R (task8 3 (l a) (l b) s d Z e Z) ∧ R (task8 3 (l (r a)) (l (r b)) s d Z e Z)) ∨
    (tagN a = lit 3 ∧ tagN b = lit 3 ∧ l a = l b ∧ R (task8 3 (l (r a)) (l (r b)) s d Z (S e) Z)) ∨
    (tagN a = lit 4 ∧ tagN b = lit 4 ∧ l (r a) = l (r b) ∧ R (task8 3 (l a) (l b) s d Z e Z)) ∨
    (tagN a = lit 5 ∧ tagN b = lit 5 ∧ R (task8 3 (l a) (l b) s d Z e Z)) := by
  simp [tmSubCases,matching,atVar] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task8_guards
  · have hidx := hg.2.2.2.2 _ rfl
    task8_guards
    exact .inl ⟨hg.2.1,hg.2.2.1,hg.2.2.2.1,hidx⟩
  · have h1 := he _ List.mem_cons_self
    simp only [tmSh,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    have hidx := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inl ⟨hg.2.1,hidx,h1⟩)
  · have hidx := hg.2.2.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inl ⟨hg.2.1,hg.2.2.1,hg.2.2.2.1,hidx⟩))
  · have h1 := he _ List.mem_cons_self
    simp only [tmSu,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    rw [show (lit 1:X)=S Z from rfl,addS,addZ] at h1
    have hout := hg.2.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inl ⟨hg.2.1,hg.2.2.1,hout,h1⟩)))
  · have h1 := he _ List.mem_cons_self
    have h2 := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tmSu,mk,List.map_cons,List.map_nil] at h1 h2
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inr (.inl ⟨hg.2.1,hout,h1,h2⟩))))
  · have h1 := he _ List.mem_cons_self
    simp only [tmSu,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    rw [show (lit 1:X)=S Z from rfl,addS,addZ] at h1
    have hout := hg.2.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hg.2.1,hg.2.2.1,hout,h1⟩)))))
  · have h1 := he _ List.mem_cons_self
    simp only [tmSu,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    have hout := hg.2.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hg.2.1,hg.2.2.1,hout,h1⟩))))))
  · have h1 := he _ List.mem_cons_self
    simp only [tmSu,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hg.2.1,hout,h1⟩))))))

end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem tmSubView (s a b d e : Q B) (h : TmSubN s a b d e) :
    (tagN a = Aperture.PRA.lit 0 ∧ half (l a) <ₚ d ∧ tagN b = Aperture.PRA.lit 0 ∧ half (l b) = half (l a)) ∨
    (tagN a = Aperture.PRA.lit 0 ∧ half (l a) = d ∧ TmShiftN s b Aperture.PRA.Z d Aperture.PRA.Z e) ∨
    (tagN a = Aperture.PRA.lit 0 ∧ d <ₚ half (l a) ∧ tagN b = Aperture.PRA.lit 0 ∧ half (l b) = Aperture.PRA.P (half (l a))) ∨
    (tagN a = Aperture.PRA.lit 1 ∧ tagN b = Aperture.PRA.lit 1 ∧ l a = l b ∧ TmSubN s (l (r a)) (l (r b)) (Aperture.PRA.S d) e) ∨
    (tagN a = Aperture.PRA.lit 2 ∧ tagN b = Aperture.PRA.lit 2 ∧ TmSubN s (l a) (l b) d e ∧ TmSubN s (l (r a)) (l (r b)) d e) ∨
    (tagN a = Aperture.PRA.lit 3 ∧ tagN b = Aperture.PRA.lit 3 ∧ l a = l b ∧ TmSubN s (l (r a)) (l (r b)) d (Aperture.PRA.S e)) ∨
    (tagN a = Aperture.PRA.lit 4 ∧ tagN b = Aperture.PRA.lit 4 ∧ l (r a) = l (r b) ∧ TmSubN s (l a) (l b) d e) ∨
    (tagN a = Aperture.PRA.lit 5 ∧ tagN b = Aperture.PRA.lit 5 ∧ TmSubN s (l a) (l b) d e) := by
  obtain ⟨c,hc,hg,he⟩ := taskInvert _ h
  exact tmSubCaseView (TaskValid (B:=B)) s a b d e c (caseGroup8 3 _ _ _ _ _ _ _ c hc hg) hg he

/-- A literal canonical de Bruijn variable plugged with an arbitrary
canonical term at zero depth gives that same term. This closes the
counterexample to raw-code candidates for the identity lambda. -/
theorem identitySubCanonical (s b : Q B) (hs : Canon .term s) (hb : Canon .term b)
    (h : SubTask s (varN Aperture.PRA.Z) b) : s=b := by
  change TmSubN s (varN Aperture.PRA.Z) b Aperture.PRA.Z Aperture.PRA.Z at h
  rcases tmSubView s (varN Aperture.PRA.Z) b Aperture.PRA.Z Aperture.PRA.Z h with
    ⟨ha,hl,_,_⟩|⟨_,_,hm⟩|⟨ha,hl,_,_⟩|⟨ha,_,_,_⟩|⟨ha,_,_,_⟩|⟨ha,_,_,_⟩|⟨ha,_,_,_⟩|⟨ha,_,_⟩
  · rw [varIndex] at hl
    exact False.elim (Aperture.PRA.notLT _ hl)
  · exact tmShiftZero _ _ _ _ hs hb hm
  · rw [varIndex] at hl
    exact False.elim (Aperture.PRA.notLT _ hl)
  all_goals rw [varTag] at ha
  all_goals have eq := litInj (a:=0) ha
  all_goals omega

#print axioms tmSubView
#print axioms identitySubCanonical
end
end NativeLongAsk.FinitePlan.Numeric
