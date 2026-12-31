import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralHenkinCompare
import FiniteOrderAnalysis.HenkinCollapseWellFounded
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIndexDefs
set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped Classical
namespace ClassicalBuchholz.GeneralObject.Padding
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseWellFounded
open ClassicalBuchholz.GeneralNumeric.ModelSyntax
noncomputable section
variable {B : Base}
def Valid (v : PR 1) (a : Q B) : Prop := one v a=S 0

theorem validSeen (v : PR 1) : UnaryVisible B (Valid v) :=
  fun hr t=>same (Term.one v t) (Term.fixed hr (S 0))

theorem paddedRelation (p : PR 2) (v : PR 1) (a b : Q B) :
    below (GeneralNumeric.pad p v) a b ↔
      if Valid v a then Valid v b ∧ below p a b else Valid v b ∨ a < b := by
  change Aperture.PRA.at2 (GeneralNumeric.pad p v) a b=Numerics.S 0 ↔ _
  unfold Aperture.PRA.at2 GeneralNumeric.pad
  rw [Aperture.PRA.Packed.eqIfE']
  simp only [Aperture.PRA.oneE,Aperture.PRA.incE,Aperture.PRA.Equations.zero,
    Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,succExact,zeroExact]
  change (if Valid v a then _ else _)=Numerics.S 0 ↔ _
  by_cases ha : Valid v a
  · rw [ite_eq_left ha,ite_eq_left ha,Aperture.PRA.Packed.eqIfE']
    simp only [Aperture.PRA.oneE,Aperture.PRA.incE,Aperture.PRA.Equations.zero,
      Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
      show (1:Fin 2)=Fin.succ 0 by rfl,succExact,zeroExact]
    change (if Valid v b then Aperture.PRA.at2 p a b else 0)=Numerics.S 0 ↔ _
    by_cases hb : Valid v b
    · simp [hb,FiniteOrderAnalysis.HenkinOrderProduct.below]
      rfl
    · simp [hb,Ne.symm (S_ne_zero (0:Q B))]
  · rw [ite_eq_right ha,ite_eq_right ha,Aperture.PRA.Packed.eqIfE']
    simp only [Aperture.PRA.oneE,Aperture.PRA.incE,Aperture.PRA.Equations.zero,
      Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
      show (1:Fin 2)=Fin.succ 0 by rfl,succExact,zeroExact]
    change (if Valid v b then Numerics.S 0 else _) = Numerics.S 0 ↔ _
    by_cases hb : Valid v b
    · simp [hb]
    · rw [ite_eq_right hb]
      by_cases h : a < b
      · rw [Aperture.PRA.Packed.ltIfYes]
        · simp [hb,h,Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]
        · simp only [Aperture.PRA.Equations.proj]
          change Numerics.S a≤b at h
          change Aperture.PRA.at2 Aperture.Code.minus b (Aperture.PRA.S a)=Aperture.PRA.Z
          rw [zeroExact,succExact]
          exact sub_is_zero.mpr h
      · rw [Aperture.PRA.Packed.ltIfNo]
        · simp [hb,h,Aperture.PRA.Equations.zero,zeroExact,Ne.symm (S_ne_zero (0:Q B))]
        · simp only [Aperture.PRA.Equations.proj]
          change Aperture.PRA.at2 Aperture.Code.minus a b=Aperture.PRA.Z
          rw [zeroExact]
          have hl : b≤a := by
            rcases Numerics.trichotomy a b with l|e|r
            · exact False.elim (h l)
            · rw [e]; exact Numerics.le_refl _
            · exact Numerics.lt_le r
          exact sub_is_zero.mpr hl

theorem paddedNoBad (p : PR 2) (v : PR 1)
    (wf : NoBad B (Restrict (Valid v) (below p))) :
    NoBad B (below (GeneralNumeric.pad p v)) := by
  rintro ⟨A,⟨x,hx⟩,step⟩
  have everyValid : ∀ x, Mem B A x → Valid v x := by
    intro x hx
    apply Classical.byContradiction
    intro h
    let P (x : Q B) := Mem B A x ∧ ¬Valid v x
    have vis : UnaryVisible B P := fun hr t=>Form.conj (memVisible A hr t) ((validSeen v) hr t).neg
    obtain ⟨a,⟨ha,hv⟩,hm⟩ := minimal (natNoBad B) vis (show ∃ x,P x from ⟨x,hx,h⟩)
    obtain ⟨b,hb,hl⟩ := step a ha
    have e := (paddedRelation p v b a).mp hl
    by_cases hV : Valid v b
    · rw [ite_eq_left hV] at e
      exact hv e.1
    · rw [ite_eq_right hV] at e
      rcases e with e|e
      · exact hv e
      · exact hm b ⟨hb,hV⟩ e
  apply wf
  refine ⟨A,⟨x,hx⟩,?_⟩
  intro a ha
  obtain ⟨b,hb,hl⟩ := step a ha
  have e := (paddedRelation p v b a).mp hl
  rw [ite_eq_left (everyValid b hb)] at e
  exact ⟨b,hb,everyValid b hb,everyValid a ha,e.2⟩

/-- Literal raw index conditions on its admitted suffix. -/
structure Ordered (p : PR 2) (v : PR 1) (B : Base) where
  irrefl : ∀ a : Q B, Valid v a → ¬below p a a
  trans : ∀ a b c : Q B, Valid v a → Valid v b → Valid v c →
    below p a b → below p b c → below p a c
  total : ∀ a b : Q B, Valid v a → Valid v b → below p a b ∨ a=b ∨ below p b a
  topValid : Valid v (0 : Q B)
  top : ∀ a : Q B, Valid v a → a≠0 → below p a 0
  wf : NoBad B (Restrict (Valid v) (below p))

@[instance_reducible] def paddedInput (p : PR 2) (v : PR 1) (B : Base) : TagInput (Q B) :=
  ⟨GeneralNumeric.pad p v,v⟩

theorem paddedLaws (p : PR 2) (v : PR 1) (o : Ordered p v B) :
    @Compare.TagLaws B (paddedInput p v B) := by
  letI : TagInput (Q B) := paddedInput p v B
  have tb (a b : Q B) : tagBefore a b ↔ below (GeneralNumeric.pad p v) a b := by
    unfold tagBefore
    rw [Aperture.PRA.O,succExact,zeroExact]
    rfl
  have va (a : Q B) : tagAdmitted a ↔ Valid v a := by
    unfold tagAdmitted
    rw [Aperture.PRA.O,succExact,zeroExact]
    rfl
  have rr (a b : Q B) := (tb a b).trans (paddedRelation p v a b)
  refine {total := ?_,trans:=?_,irrefl:=?_,top:=?_,suffix:=?_,wf:=?_}
  · intro a b
    rw [rr,rr]
    by_cases ha : Valid v a <;> by_cases hb : Valid v b <;> simp [ha,hb]
    · exact o.total a b ha hb
    · exact Numerics.trichotomy a b
  · intro a b c h g
    rw [rr] at h g ⊢
    by_cases ha : Valid v a <;> by_cases hb : Valid v b <;> by_cases hc : Valid v c <;>
      simp [ha,hb,hc] at h g ⊢
    · exact o.trans a b c ha hb hc h g
    · exact Numerics.lt_trans h g
  · intro a
    rw [rr]
    by_cases ha : Valid v a
    · simpa [ha] using o.irrefl a ha
    · simp [ha,Numerics.not_lt (Numerics.le_refl a)]
  · intro a ha
    rw [rr]
    by_cases hv : Valid v a
    · simp [hv,o.topValid,o.top a hv ha]
    · simp [hv,o.topValid]
  · intro a b ha h
    rw [va] at ha ⊢
    rw [rr,ite_eq_left ha] at h
    exact h.1
  · intro h
    apply paddedNoBad p v o.wf
    obtain ⟨A,ne,step⟩ := h
    exact ⟨A,ne,fun a ha=>by obtain ⟨b,hb,hba⟩:=step a ha; exact ⟨b,hb,(tb b a).mp hba⟩⟩

#print axioms paddedRelation
#print axioms paddedNoBad
#print axioms paddedLaws
end
end ClassicalBuchholz.GeneralObject.Padding
