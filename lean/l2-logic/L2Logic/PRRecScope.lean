import L2Logic.PRRecFrame

/-! Free-name bookkeeping for actual primitive-recursion trace
formulas and their fresh witness substitutions. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls

theorem termSubstFree {a : Term} {x v : Nat} {t : Term} (h : v∈(a.subst x t).vars) :
    (v∈a.vars ∧ v≠x) ∨ v∈t.vars := by
  induction a with
  | var y =>
    by_cases e : y=x
    · exact .inr (by simpa [Term.subst,e] using h)
    · have hv : v=y:=by simpa [Term.subst,e,Term.vars] using h
      exact .inl ⟨by simp [Term.vars,hv],hv ▸ e⟩
  | zero=>simp [Term.subst,Term.vars] at h
  | succ a ih=>exact ih h
  | add a b ih jh=>
    simp only [Term.subst,Term.vars,List.mem_append] at h
    rcases h with h|h
    · rcases ih h with ⟨h,ne⟩|h
      · exact .inl ⟨List.mem_append_left _ h,ne⟩
      · exact .inr h
    · rcases jh h with ⟨h,ne⟩|h
      · exact .inl ⟨List.mem_append_right _ h,ne⟩
      · exact .inr h
  | mul a b ih jh=>
    simp only [Term.subst,Term.vars,List.mem_append] at h
    rcases h with h|h
    · rcases ih h with ⟨h,ne⟩|h
      · exact .inl ⟨List.mem_append_left _ h,ne⟩
      · exact .inr h
    · rcases jh h with ⟨h,ne⟩|h
      · exact .inl ⟨List.mem_append_right _ h,ne⟩
      · exact .inr h

theorem formSubstFree {p : L2.Form} {x v : Nat} {t : Term} (h : v∈(p.subst0 x t).freeNumVars) :
    (v∈p.freeNumVars ∧ v≠x) ∨ v∈t.vars := by
  induction p with
  | eq a b =>
    simp only [L2.Form.subst0,L2.Form.freeNumVars,List.mem_append] at h
    rcases h with h|h
    · rcases termSubstFree h with ⟨h,ne⟩|h
      · exact .inl ⟨List.mem_append_left _ h,ne⟩
      · exact .inr h
    · rcases termSubstFree h with ⟨h,ne⟩|h
      · exact .inl ⟨List.mem_append_right _ h,ne⟩
      · exact .inr h
  | lt a b =>
    simp only [L2.Form.subst0,L2.Form.freeNumVars,List.mem_append] at h
    rcases h with h|h
    · rcases termSubstFree h with ⟨h,ne⟩|h
      · exact .inl ⟨List.mem_append_left _ h,ne⟩
      · exact .inr h
    · rcases termSubstFree h with ⟨h,ne⟩|h
      · exact .inl ⟨List.mem_append_right _ h,ne⟩
      · exact .inr h
  | mem a X=>exact termSubstFree h
  | imp p q ih jh=>
    simp only [L2.Form.subst0,L2.Form.freeNumVars,List.mem_append] at h
    rcases h with h|h
    · rcases ih h with ⟨h,ne⟩|h
      · exact .inl ⟨List.mem_append_left _ h,ne⟩
      · exact .inr h
    · rcases jh h with ⟨h,ne⟩|h
      · exact .inl ⟨List.mem_append_right _ h,ne⟩
      · exact .inr h
  | neg p ih=>exact ih h
  | all1 X p ih=>exact ih h
  | all0 z p ih=>
    by_cases e : z=x
    · subst z
      simp only [L2.Form.subst0,ite_true,L2.Form.freeNumVars,List.mem_filter,bne_iff_ne] at h
      exact .inl ⟨List.mem_filter.mpr ⟨h.1,by simpa using h.2⟩,h.2⟩
    · simp only [L2.Form.subst0,ite_eq_right e,L2.Form.freeNumVars,List.mem_filter,bne_iff_ne] at h
      rcases ih h.1 with ⟨h',ne⟩|h'
      · exact .inl ⟨List.mem_filter.mpr ⟨h',by simpa using h.2⟩,ne⟩
      · exact .inr h'

theorem betaFreeSubset {b c i r : Term} {x : Nat} (h : x∈(betaL2 b c i r).freeNumVars) :
    x∈b.vars ∨ x∈c.vars ∨ x∈i.vars ∨ x∈r.vars :=
  PALogic.PAControls.freeVars_betaForm_subset (by rwa [betaL2,L2Logic.ofPA_freeNumVars] at h)

namespace RecFrame

def slotNames (F : RecFrame) := [F.B,F.C,F.I,F.U,F.V]
def FormClean (F : RecFrame) (p : L2.Form) := ∀ x∈F.slotNames,x∉p.freeNumVars
def ContextClean (F : RecFrame) (Γ : List L2.Form) := ∀ p∈Γ,F.FormClean p

theorem cleanProtected {F : RecFrame} {t : Term} (h : F.Clean t) {x : Nat} (hx : x∈F.slotNames) : x∉t.vars :=
  h x (List.mem_cons_of_mem _ hx)

theorem contextAppend {F : RecFrame} {Γ Δ : List L2.Form} (h : F.ContextClean Γ) (k : F.ContextClean Δ) :
    F.ContextClean (Γ++Δ) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (k p)

theorem contextOne {F : RecFrame} {p : L2.Form} (h : F.FormClean p) : F.ContextClean [p] := by
  intro q hq; have e : q=p:=by simpa using hq
  subst q; exact h

theorem initialScope {F : RecFrame} (ready : F.Ready) {x : Nat} (hx : x∈F.slotNames) (ne : x≠F.U) :
    x∉F.initial.freeNumVars := by
  simp only [slotNames,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e|e|e|e|e
  · exact e.symm ▸ ready.2.1
  · exact e.symm ▸ ready.2.2.1
  · exact e.symm ▸ ready.2.2.2.1
  · exact False.elim (ne e)
  · exact e.symm ▸ ready.2.2.2.2.1

theorem stepScope {F : RecFrame} (ready : F.Ready) {x : Nat} (hx : x∈F.slotNames)
    (ni : x≠F.I) (nu : x≠F.U) (nv : x≠F.V) : x∉F.step.freeNumVars := by
  simp only [slotNames,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e|e|e|e|e
  · exact e.symm ▸ ready.2.2.2.2.2.1
  · exact e.symm ▸ ready.2.2.2.2.2.2.1
  · exact False.elim (ni e)
  · exact False.elim (nu e)
  · exact False.elim (nv e)

theorem initFree {F : RecFrame} (ready : F.Ready) {b c : Term} {x : Nat} (hx : x∈F.slotNames)
    (h : x∈(F.init b c).freeNumVars) : x∈b.vars ∨ x∈c.vars := by
  simp only [init,initBody,L2.Form.ex0,L2.Form.and,L2.Form.freeNumVars,List.mem_filter,bne_iff_ne,List.mem_append] at h
  rcases h with ⟨h|h,ne⟩
  · have e:=betaFreeSubset h
    simpa [Term.vars,ne] using e
  · exact False.elim (initialScope ready hx ne h)

theorem moveFree {F : RecFrame} (ready : F.Ready) {b c : Term} {x : Nat} (hx : x∈F.slotNames)
    (ni : x≠F.I) (h : x∈(F.move b c).freeNumVars) : x∈b.vars ∨ x∈c.vars := by
  simp only [move,moveBody,L2.Form.ex0,L2.Form.and,L2.Form.freeNumVars,List.mem_filter,bne_iff_ne,List.mem_append] at h
  rcases h with ⟨⟨h|h|h,nv⟩,nu⟩
  · have e:=betaFreeSubset h
    simpa [Term.vars,ni,nu] using e
  · have e:=betaFreeSubset h
    simpa [Term.vars,ni,nv] using e
  · exact False.elim (stepScope ready hx ni nu nv h)

theorem stateFree {F : RecFrame} (ready : F.Ready) {b c k : Term} {x : Nat} (hx : x∈F.slotNames)
    (h : x∈(F.state b c k).freeNumVars) : x∈b.vars ∨ x∈c.vars ∨ x∈k.vars := by
  simp only [state,L2.Form.and,L2.Form.freeNumVars,List.mem_append] at h
  rcases h with h|h
  · exact (initFree ready hx h).elim Or.inl (fun e=>.inr (.inl e))
  · simp only [moves,L2.Form.freeNumVars,List.mem_filter,bne_iff_ne,List.mem_append,Term.vars,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with ⟨(e|e)|e,ne⟩
    · exact False.elim (ne e)
    · exact .inr (.inr e)
    · exact (moveFree ready hx ne e).elim Or.inl (fun e=>.inr (.inl e))

theorem stateClean {F : RecFrame} (ready : F.Ready) {b c k : Term} (hb : F.Clean b) (hc : F.Clean c)
    (hk : F.Clean k) : F.FormClean (F.state b c k) := by
  intro x hx h
  rcases stateFree ready hx h with e|e|e
  · exact cleanProtected hb hx e
  · exact cleanProtected hc hx e
  · exact cleanProtected hk hx e

theorem innerStateClean {F : RecFrame} (ready : F.Ready) {b k : Term} (hb : F.Clean b) (hk : F.Clean k) :
    F.FormClean (.ex0 F.C (F.state b (.var F.C) k)) := by
  intro x hx h
  simp only [L2.Form.ex0,L2.Form.freeNumVars,List.mem_filter,bne_iff_ne] at h
  rcases stateFree ready hx h.1 with e|e|e
  · exact cleanProtected hb hx e
  · exact h.2 (by simpa [Term.vars] using e)
  · exact cleanProtected hk hx e

theorem stateExClean {F : RecFrame} (ready : F.Ready) {k : Term} (hk : F.Clean k) :
    F.FormClean (F.stateEx k) := by
  intro x hx h
  simp only [stateEx,L2.Form.ex0,L2.Form.freeNumVars,List.mem_filter,bne_iff_ne] at h
  rcases stateFree ready hx h.1.1 with e|e|e
  · exact h.2 (by simpa [Term.vars] using e)
  · exact h.1.2 (by simpa [Term.vars] using e)
  · exact cleanProtected hk hx e

theorem contextNoI {F : RecFrame} {Γ : List L2.Form} (h : F.ContextClean Γ) : ∀ p∈Γ,F.I∉p.freeNumVars :=
  fun p hp=>h p hp _ (by simp [slotNames])
theorem contextNoU {F : RecFrame} {Γ : List L2.Form} (h : F.ContextClean Γ) : ∀ p∈Γ,F.U∉p.freeNumVars :=
  fun p hp=>h p hp _ (by simp [slotNames])
theorem contextNoV {F : RecFrame} {Γ : List L2.Form} (h : F.ContextClean Γ) : ∀ p∈Γ,F.V∉p.freeNumVars :=
  fun p hp=>h p hp _ (by simp [slotNames])

theorem cleanBeta {F : RecFrame} {b c i r : Term} (hb : F.Clean b) (hc : F.Clean c) (hi : F.Clean i)
    (hr : F.Clean r) : F.FormClean (betaL2 b c i r) := by
  intro v hv h
  rcases betaFreeSubset h with e|e|e|e
  · exact cleanProtected hb hv e
  · exact cleanProtected hc hv e
  · exact cleanProtected hi hv e
  · exact cleanProtected hr hv e

theorem cleanInitialAt {F : RecFrame} (ready : F.Ready) {u : Term} (hu : F.Clean u) :
    F.FormClean (F.initial.subst0 F.U u) := by
  intro x hx h
  rcases formSubstFree h with ⟨h,ne⟩|h
  · exact initialScope ready hx ne h
  · exact cleanProtected hu hx h

theorem cleanStepAt {F : RecFrame} (ready : F.Ready) {i u v : Term}
    (hi : F.Clean i) (hu : F.Clean u) (hv : F.Clean v) :
    F.FormClean (((F.step.subst0 F.I i).subst0 F.U u).subst0 F.V v) := by
  intro x hx h
  rcases formSubstFree h with ⟨h,nv⟩|h
  · rcases formSubstFree h with ⟨h,nu⟩|h
    · rcases formSubstFree h with ⟨h,ni⟩|h
      · exact stepScope ready hx ni nu nv h
      · exact cleanProtected hi hx h
    · exact cleanProtected hu hx h
  · exact cleanProtected hv hx h

end RecFrame
#print axioms RecFrame.stateExClean
end L2Logic.ACA0.Context
