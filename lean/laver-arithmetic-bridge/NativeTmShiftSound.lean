import NativeTmShift
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem tmShiftCaseView (R : X → Prop) (a b d δ e ε : X) (c : LCase)
    (hc : c ∈ tmShiftCases)
    (hg : ∀ g ∈ c.guards, LG.holdsModel (task8 2 a b Z d δ e ε) g)
    (he : ∀ es ∈ c.children, R (packN (es.map (fun t => at1 t.compile (task8 2 a b Z d δ e ε))))) :
    (tagN a = lit 0 ∧ tagN b = lit 0 ∧ half (l b) = shiftedIndex d δ (half (l a))) ∨
    (tagN a = lit 1 ∧ tagN b = lit 1 ∧ R (task8 0 (l a) (l b) Z e ε Z Z) ∧
      R (task8 2 (l (r a)) (l (r b)) Z (S d) δ e ε)) ∨
    (tagN a = lit 2 ∧ tagN b = lit 2 ∧ R (task8 2 (l a) (l b) Z d δ e ε) ∧
      R (task8 2 (l (r a)) (l (r b)) Z d δ e ε)) ∨
    (tagN a = lit 3 ∧ tagN b = lit 3 ∧ l a = l b ∧
      R (task8 2 (l (r a)) (l (r b)) Z d δ (S e) ε)) ∨
    (tagN a = lit 4 ∧ tagN b = lit 4 ∧ R (task8 2 (l a) (l b) Z d δ e ε) ∧
      R (task8 0 (l (r a)) (l (r b)) Z e ε Z Z)) ∨
    (tagN a = lit 5 ∧ tagN b = lit 5 ∧ R (task8 2 (l a) (l b) Z d δ e ε)) := by
  simp [tmShiftCases,matching,atVar] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task8_guards
  · have hidx := hg.2.2.2 _ rfl
    task8_guards
    exact .inl ⟨hg.2.1,hg.2.2.1,hidx⟩
  · have h1 := he _ List.mem_cons_self
    have h2 := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tySh,tmSh,mk,List.map_cons,List.map_nil] at h1 h2
    task8_guards
    rw [show (lit 1:X)=S Z from rfl,addS,addZ] at h2
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inl ⟨hg.2.1,hout,h1,h2⟩)
  · have h1 := he _ List.mem_cons_self
    have h2 := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tmSh,mk,List.map_cons,List.map_nil] at h1 h2
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inl ⟨hg.2.1,hout,h1,h2⟩))
  · have h1 := he _ List.mem_cons_self
    simp only [tmSh,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    rw [show (lit 1:X)=S Z from rfl,addS,addZ] at h1
    have hout := hg.2.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inl ⟨hg.2.1,hg.2.2.1,hout,h1⟩)))
  · have h1 := he _ List.mem_cons_self
    have h2 := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tySh,tmSh,mk,List.map_cons,List.map_nil] at h1 h2
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inr (.inr (.inr (.inl ⟨hg.2.1,hout,h1,h2⟩))))
  · have h1 := he _ List.mem_cons_self
    simp only [tmSh,mk,List.map_cons,List.map_nil] at h1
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

theorem tmShiftView (a b d δ e ε : Q B) (h : TmShiftN a b d δ e ε) :
    (tagN a = Aperture.PRA.lit 0 ∧ tagN b = Aperture.PRA.lit 0 ∧ half (l b) = shiftedIndex d δ (half (l a))) ∨
    (tagN a = Aperture.PRA.lit 1 ∧ tagN b = Aperture.PRA.lit 1 ∧ TyShiftN (l a) (l b) e ε ∧
      TmShiftN (l (r a)) (l (r b)) (Aperture.PRA.S d) δ e ε) ∨
    (tagN a = Aperture.PRA.lit 2 ∧ tagN b = Aperture.PRA.lit 2 ∧ TmShiftN (l a) (l b) d δ e ε ∧
      TmShiftN (l (r a)) (l (r b)) d δ e ε) ∨
    (tagN a = Aperture.PRA.lit 3 ∧ tagN b = Aperture.PRA.lit 3 ∧ l a = l b ∧
      TmShiftN (l (r a)) (l (r b)) d δ (Aperture.PRA.S e) ε) ∨
    (tagN a = Aperture.PRA.lit 4 ∧ tagN b = Aperture.PRA.lit 4 ∧ TmShiftN (l a) (l b) d δ e ε ∧
      TyShiftN (l (r a)) (l (r b)) e ε) ∨
    (tagN a = Aperture.PRA.lit 5 ∧ tagN b = Aperture.PRA.lit 5 ∧ TmShiftN (l a) (l b) d δ e ε) := by
  obtain ⟨c,hc,hg,he⟩ := taskInvert _ h
  exact tmShiftCaseView (TaskValid (B:=B)) a b d δ e ε c (caseGroup8 2 _ _ _ _ _ _ _ c hc hg) hg he

theorem tmShiftZero (a b d e : Q B) (ha : Canon .term a) (hb : Canon .term b)
    (h : TmShiftN a b d Aperture.PRA.Z e Aperture.PRA.Z) : a=b := by
  let P (a : Q B) := Canon .term a → ∀ b d e : Q B, Canon .term b → TmShiftN a b d Aperture.PRA.Z e Aperture.PRA.Z → a=b
  have hP : Predicate B P := by
    apply Form.arr
    · exact witnessCanon (root.next _) .term (Term.here B _)
    · apply allQ
      apply allQ
      apply allQ
      apply Form.arr
      · exact witnessCanon (root.next _ |>.next _ |>.next _ |>.next _) .term ((Term.here B (ext .nat base)).old.old)
      · apply Form.arr
        · exact witnessTmShift (root.next _ |>.next _ |>.next _ |>.next _)
            ((Term.here B base).old.old.old) ((Term.here B (ext .nat base)).old.old)
            ((Term.here B (ext .nat (ext .nat base))).old)
            (Term.fixed (root.next _ |>.next _ |>.next _ |>.next _) Aperture.PRA.Z)
            (Term.here B _) (Term.fixed (root.next _ |>.next _ |>.next _ |>.next _) Aperture.PRA.Z)
        · exact same ((Term.here B base).old.old.old) ((Term.here B (ext .nat base)).old.old)
  have H : ∀ a, P a := by
    apply strongQ hP
    intro a ih ha b d e hb hs
    rcases tmShiftView a b d Aperture.PRA.Z e Aperture.PRA.Z hs with
      ⟨h1,h2,hidx⟩|⟨h1,h2,hx,hy⟩|⟨h1,h2,hx,hy⟩|⟨h1,h2,he,hy⟩|⟨h1,h2,hx,hy⟩|⟨h1,h2,hx⟩
    · rw [shiftZeroIndex] at hidx
      exact (canonVarFields a ha h1).trans ((congrArg varN hidx.symm).trans (canonVarFields b hb h2).symm)
    · obtain ⟨ca,cb,ea⟩ := canonLamFields a ha h1
      obtain ⟨cc,cd,eb⟩ := canonLamFields b hb h2
      have lt2 : Aperture.PRA.LTh (l (r a)) a := by
        have h := (ctor2ChildrenLess (l a) (l (r a)) 1).2; rwa [← ea] at h
      have eq1 := tyShiftZero _ _ _ ca cc hx
      have eq2 := ih _ ((praLtBridge _ _).mp lt2) cb _ _ _ cd hy
      calc
        a = ctor2 (l a) (l (r a)) 1 := ea
        _ = ctor2 (l b) (l (r b)) 1 := by rw [eq1,eq2]
        _ = b := eb.symm
    · obtain ⟨ca,cb,ea⟩ := canonAppFields a ha h1
      obtain ⟨cc,cd,eb⟩ := canonAppFields b hb h2
      have ea' : a = ctor2 (l a) (l (r a)) 2 := ea
      have lt1 : Aperture.PRA.LTh (l a) a := by
        have h := (ctor2ChildrenLess (l a) (l (r a)) 2).1; rwa [← ea'] at h
      have lt2 : Aperture.PRA.LTh (l (r a)) a := by
        have h := (ctor2ChildrenLess (l a) (l (r a)) 2).2; rwa [← ea'] at h
      have eq1 := ih _ ((praLtBridge _ _).mp lt1) ca _ _ _ cc hx
      have eq2 := ih _ ((praLtBridge _ _).mp lt2) cb _ _ _ cd hy
      calc
        a = appN (l a) (l (r a)) := ea
        _ = appN (l b) (l (r b)) := by rw [eq1,eq2]
        _ = b := eb.symm
    · obtain ⟨_,cb,ea⟩ := canonGenFields a ha h1
      obtain ⟨_,cd,eb⟩ := canonGenFields b hb h2
      have lt2 : Aperture.PRA.LTh (l (r a)) a := by
        have h := (ctor2ChildrenLess (l a) (l (r a)) 3).2; rwa [← ea] at h
      have eq2 := ih _ ((praLtBridge _ _).mp lt2) cb _ _ _ cd hy
      calc
        a = ctor2 (l a) (l (r a)) 3 := ea
        _ = ctor2 (l b) (l (r b)) 3 := by rw [he,eq2]
        _ = b := eb.symm
    · obtain ⟨ca,cb,ea⟩ := canonSpecFields a ha h1
      obtain ⟨cc,cd,eb⟩ := canonSpecFields b hb h2
      have lt1 : Aperture.PRA.LTh (l a) a := by
        have h := (ctor2ChildrenLess (l a) (l (r a)) 4).1; rwa [← ea] at h
      have eq1 := ih _ ((praLtBridge _ _).mp lt1) ca _ _ _ cc hx
      have eq2 := tyShiftZero _ _ _ cb cd hy
      calc
        a = ctor2 (l a) (l (r a)) 4 := ea
        _ = ctor2 (l b) (l (r b)) 4 := by rw [eq1,eq2]
        _ = b := eb.symm
    · obtain ⟨ca,ea⟩ := canonAskFields a ha h1
      obtain ⟨cc,eb⟩ := canonAskFields b hb h2
      have hodd : parity a ≠ Aperture.PRA.Z := by rw [ea]; unfold askN; rw [forkN_eq,parityOdd]; exact Aperture.PRA.Equations.nz _
      have eq1 := ih _ ((praLtBridge _ _).mp (oddChildrenLess _ hodd).1) ca _ _ _ cc hx
      calc
        a = askN (l a) := ea
        _ = askN (l b) := by rw [eq1]
        _ = b := eb.symm
  exact H a ha b d e hb h

#print axioms tmShiftView
#print axioms tmShiftZero
end
end NativeLongAsk.FinitePlan.Numeric
