import NativeTyShift
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem allCaseGroup (c : LCase) (hc : c ∈ relCases) :
    ∃ g : Nat, c ∈ relGroup g ∧ opEq g ∈ c.guards := by
  simp only [relCases,List.mem_append] at hc
  rcases hc with ((((((hc|hc)|hc)|hc)|hc)|hc)|hc)
  · refine ⟨0,hc,?_⟩
    simp [tyShiftCases] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp [RC,matching]
  · refine ⟨1,hc,?_⟩
    simp [tySubCases] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RC,matching]
  · refine ⟨2,hc,?_⟩
    simp [tmShiftCases] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RC,matching]
  · refine ⟨3,hc,?_⟩
    simp [tmSubCases] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RC,matching]
  · refine ⟨4,hc,?_⟩
    simp [tmTySubCases] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RC,matching]
  · have hc' := hc
    simp [churchCases] at hc
    rcases hc with rfl|rfl|rfl
    · exact ⟨5,hc',by simp [RC]⟩
    · exact ⟨5,hc',by simp [RC]⟩
    · exact ⟨6,hc',by simp [RC]⟩
  · refine ⟨7,hc,?_⟩
    simp [stepCases] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RC]

theorem caseGroup8 (g : Nat) (a b s d δ e ε : X) (c : LCase)
    (hc : c ∈ relCases) (hg : ∀ u ∈ c.guards, LG.holdsModel (task8 g a b s d δ e ε) u) :
    c ∈ relGroup g := by
  obtain ⟨j,hj,h⟩ := allCaseGroup c hc
  have he := hg _ h
  task8_guards
  have eq := litInj he
  subst j
  exact hj

/-- Exact inversion of the type-shift rules in an arbitrary model.
The recursively supplied relation is left abstract to avoid hard-coded
worklist search or proof-budget assumptions. -/
theorem tyShiftCaseView (R : X → Prop) (a b d δ : X) (c : LCase)
    (hc : c ∈ tyShiftCases)
    (hg : ∀ g ∈ c.guards, LG.holdsModel (task8 0 a b Z d δ Z Z) g)
    (he : ∀ es ∈ c.children, R (packN (es.map (fun e => at1 e.compile (task8 0 a b Z d δ Z Z))))) :
    (tagN a = lit 0 ∧ tagN b = lit 0 ∧ half (l b) = shiftedIndex d δ (half (l a))) ∨
    (∃ k : Nat, (k=1 ∨ k=4) ∧ tagN a = lit k ∧ tagN b = lit k ∧
      R (task8 0 (l a) (l b) Z d δ Z Z) ∧ R (task8 0 (l (r a)) (l (r b)) Z d δ Z Z)) ∨
    (∃ k : Nat, (k=2 ∨ k=3) ∧ tagN a = lit k ∧ tagN b = lit k ∧ l a = l b ∧
      R (task8 0 (l (r a)) (l (r b)) Z (S d) δ Z Z)) := by
  simp [tyShiftCases,matching,atVar] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task8_guards
  · have hidx := hg.2.2.2 _ rfl
    task8_guards
    exact .inl ⟨hg.2.1,hg.2.2.1,hidx⟩
  · have h1 := he _ List.mem_cons_self
    have h2 := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tySh,mk,List.map_cons,List.map_nil] at h1 h2
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inl ⟨1,.inl rfl,hg.2.1,hout,h1,h2⟩)
  · have h1 := he _ List.mem_cons_self
    simp only [tySh,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    rw [show (lit 1:X)=S Z from rfl,addS,addZ] at h1
    have hout := hg.2.2.2 _ rfl
    task8_guards
    exact .inr (.inr ⟨2,.inl rfl,hg.2.1,hg.2.2.1,hout,h1⟩)
  · have h1 := he _ List.mem_cons_self
    simp only [tySh,mk,List.map_cons,List.map_nil] at h1
    task8_guards
    rw [show (lit 1:X)=S Z from rfl,addS,addZ] at h1
    have hout := hg.2.2.2 _ rfl
    task8_guards
    exact .inr (.inr ⟨3,.inr rfl,hg.2.1,hg.2.2.1,hout,h1⟩)
  · have h1 := he _ List.mem_cons_self
    have h2 := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tySh,mk,List.map_cons,List.map_nil] at h1 h2
    task8_guards
    have hout := hg.2.2 _ rfl
    task8_guards
    exact .inr (.inl ⟨4,.inr rfl,hg.2.1,hout,h1,h2⟩)

end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem tyShiftView (a b d δ : Q B) (h : TyShiftN a b d δ) :
    (tagN a = Aperture.PRA.lit 0 ∧ tagN b = Aperture.PRA.lit 0 ∧ half (l b) = shiftedIndex d δ (half (l a))) ∨
    (∃ k : Nat, (k=1 ∨ k=4) ∧ tagN a = Aperture.PRA.lit k ∧ tagN b = Aperture.PRA.lit k ∧
      TyShiftN (l a) (l b) d δ ∧ TyShiftN (l (r a)) (l (r b)) d δ) ∨
    (∃ k : Nat, (k=2 ∨ k=3) ∧ tagN a = Aperture.PRA.lit k ∧ tagN b = Aperture.PRA.lit k ∧ l a = l b ∧
      TyShiftN (l (r a)) (l (r b)) (Aperture.PRA.S d) δ) := by
  obtain ⟨c,hc,hg,he⟩ := taskInvert _ h
  exact tyShiftCaseView (TaskValid (B:=B)) a b d δ c (caseGroup8 0 _ _ _ _ _ _ _ c hc hg) hg he

theorem shiftZeroIndex (d i : Q B) : shiftedIndex d Aperture.PRA.Z i = i := by
  unfold shiftedIndex
  rw [Aperture.PRA.addZ]
  rcases Aperture.PRA.Exec.leOrLt d i with e|e
  · rw [Aperture.PRA.Exec.large e]
  · rw [Aperture.PRA.Exec.small e]

/-- Zero type shifting preserves the *literal canonical numeric code*,
not just its projected fields. The proof ranges over all canonical
types in an arbitrary source model. -/
theorem tyShiftZero (a b d : Q B) (ha : Canon .ty a) (hb : Canon .ty b)
    (h : TyShiftN a b d Aperture.PRA.Z) : a=b := by
  let P (a : Q B) := Canon .ty a → ∀ b d : Q B, Canon .ty b → TyShiftN a b d Aperture.PRA.Z → a=b
  have hP : Predicate B P := by
    apply Form.arr
    · exact witnessCanon (root.next _) .ty (Term.here B _)
    · apply allQ
      apply allQ
      apply Form.arr
      · exact witnessCanon (((root.next _).next _).next _) .ty ((Term.here B (ext .nat base)).old)
      · apply Form.arr
        · exact witnessTyShift (((root.next _).next _).next _)
            ((Term.here B base).old.old) ((Term.here B (ext .nat base)).old)
            (Term.here B _) (Term.fixed (((root.next _).next _).next _) Aperture.PRA.Z)
        · exact same ((Term.here B base).old.old) ((Term.here B (ext .nat base)).old)
  have H : ∀ a, P a := by
    apply strongQ hP
    intro a ih ha b d hb hs
    rcases tyShiftView a b d Aperture.PRA.Z hs with ⟨h1,h2,hidx⟩|⟨k,hk,h1,h2,hx,hy⟩|⟨k,hk,h1,h2,he,hy⟩
    · rw [shiftZeroIndex] at hidx
      calc
        a = varN (half (l a)) := canonTyVarFields a ha h1
        _ = varN (half (l b)) := congrArg varN hidx.symm
        _ = b := (canonTyVarFields b hb h2).symm
    · obtain ⟨ca,cb,ea⟩ := canonTyBinaryFields a ha k h1 hk
      obtain ⟨cc,cd,eb⟩ := canonTyBinaryFields b hb k h2 hk
      have lt1 : Aperture.PRA.LTh (l a) a := by
        have e := (ctor2ChildrenLess (l a) (l (r a)) k).1
        rw [← ea] at e; exact e
      have lt2 : Aperture.PRA.LTh (l (r a)) a := by
        have e := (ctor2ChildrenLess (l a) (l (r a)) k).2
        rw [← ea] at e; exact e
      have e1 := ih _ ((praLtBridge _ _).mp lt1) ca _ _ cc hx
      have e2 := ih _ ((praLtBridge _ _).mp lt2) cb _ _ cd hy
      calc
        a = ctor2 (l a) (l (r a)) k := ea
        _ = ctor2 (l b) (l (r b)) k := by rw [e1,e2]
        _ = b := eb.symm
    · obtain ⟨_,cb,ea⟩ := canonTyBinderFields a ha k h1 hk
      obtain ⟨_,cd,eb⟩ := canonTyBinderFields b hb k h2 hk
      have lt2 : Aperture.PRA.LTh (l (r a)) a := by
        have e := (ctor2ChildrenLess (l a) (l (r a)) k).2
        rw [← ea] at e; exact e
      have e2 := ih _ ((praLtBridge _ _).mp lt2) cb _ _ cd hy
      calc
        a = ctor2 (l a) (l (r a)) k := ea
        _ = ctor2 (l b) (l (r b)) k := by rw [he,e2]
        _ = b := eb.symm
  exact H a ha b d hb h

#print axioms tyShiftView
#print axioms tyShiftZero
end
end NativeLongAsk.FinitePlan.Numeric
