import L2Logic.ArithmeticContext

/-! Contextual versions of established equality and comparison
substitution rules in the original PA Hilbert proof builders. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem congrAddLeft {t₁ t₂ : Term} (u : Term) (h : D T Γ (.eq t₁ t₂)) :
    D T Γ (.eq (.add t₁ u) (.add t₂ u)) := by
  let z := freshVar (t₁.vars ++ u.vars)
  have hmem := freshVar_not_mem (t₁.vars ++ u.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := L2.Form.eq (.add t₁ u) (.add (.var z) u)
  have hsub := lift (T:=T) (Γ:=Γ) (.ax (.eqSubst z t₁ t₂ p trivial trivial))
  have hpt1 : p.subst0 z t₁ = L2.Form.eq (.add t₁ u) (.add t₁ u) := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem t₁ z t₁ hmem.1,
          term_subst_of_not_mem u z t₁ hmem.2]
  have hpt2 : p.subst0 z t₂ = L2.Form.eq (.add t₁ u) (.add t₂ u) := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem t₁ z t₂ hmem.1,
          term_subst_of_not_mem u z t₂ hmem.2]
  rw [hpt1, hpt2] at hsub
  exact mp (mp hsub h) (eqRefl _)

theorem congrAddRight (t : Term) {u₁ u₂ : Term} (h : D T Γ (.eq u₁ u₂)) :
    D T Γ (.eq (.add t u₁) (.add t u₂)) := by
  let z := freshVar (t.vars ++ u₁.vars)
  have hmem := freshVar_not_mem (t.vars ++ u₁.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := L2.Form.eq (.add t u₁) (.add t (.var z))
  have hsub := lift (T:=T) (Γ:=Γ) (.ax (.eqSubst z u₁ u₂ p trivial trivial))
  have hpu1 : p.subst0 z u₁ = L2.Form.eq (.add t u₁) (.add t u₁) := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem t z u₁ hmem.1,
          term_subst_of_not_mem u₁ z u₁ hmem.2]
  have hpu2 : p.subst0 z u₂ = L2.Form.eq (.add t u₁) (.add t u₂) := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem t z u₂ hmem.1,
          term_subst_of_not_mem u₁ z u₂ hmem.2]
  rw [hpu1, hpu2] at hsub
  exact mp (mp hsub h) (eqRefl _)

theorem congrAdd {t₁ t₂ u₁ u₂ : Term} (ht : D T Γ (.eq t₁ t₂)) (hu : D T Γ (.eq u₁ u₂)) :
    D T Γ (.eq (.add t₁ u₁) (.add t₂ u₂)) :=
  eqTrans (congrAddLeft u₁ ht) (congrAddRight t₂ hu)

theorem congrMulLeft {t₁ t₂ : Term} (u : Term) (h : D T Γ (.eq t₁ t₂)) :
    D T Γ (.eq (.mul t₁ u) (.mul t₂ u)) := by
  let z := freshVar (t₁.vars ++ u.vars)
  have hmem := freshVar_not_mem (t₁.vars ++ u.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := L2.Form.eq (.mul t₁ u) (.mul (.var z) u)
  have hsub := lift (T:=T) (Γ:=Γ) (.ax (.eqSubst z t₁ t₂ p trivial trivial))
  have hpt1 : p.subst0 z t₁ = L2.Form.eq (.mul t₁ u) (.mul t₁ u) := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem t₁ z t₁ hmem.1,
          term_subst_of_not_mem u z t₁ hmem.2]
  have hpt2 : p.subst0 z t₂ = L2.Form.eq (.mul t₁ u) (.mul t₂ u) := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem t₁ z t₂ hmem.1,
          term_subst_of_not_mem u z t₂ hmem.2]
  rw [hpt1, hpt2] at hsub
  exact mp (mp hsub h) (eqRefl _)

theorem congrMulRight (t : Term) {u₁ u₂ : Term} (h : D T Γ (.eq u₁ u₂)) :
    D T Γ (.eq (.mul t u₁) (.mul t u₂)) := by
  let z := freshVar (t.vars ++ u₁.vars)
  have hmem := freshVar_not_mem (t.vars ++ u₁.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := L2.Form.eq (.mul t u₁) (.mul t (.var z))
  have hsub := lift (T:=T) (Γ:=Γ) (.ax (.eqSubst z u₁ u₂ p trivial trivial))
  have hpu1 : p.subst0 z u₁ = L2.Form.eq (.mul t u₁) (.mul t u₁) := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem t z u₁ hmem.1,
          term_subst_of_not_mem u₁ z u₁ hmem.2]
  have hpu2 : p.subst0 z u₂ = L2.Form.eq (.mul t u₁) (.mul t u₂) := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem t z u₂ hmem.1,
          term_subst_of_not_mem u₁ z u₂ hmem.2]
  rw [hpu1, hpu2] at hsub
  exact mp (mp hsub h) (eqRefl _)

theorem congrMul {t₁ t₂ u₁ u₂ : Term} (ht : D T Γ (.eq t₁ t₂)) (hu : D T Γ (.eq u₁ u₂)) :
    D T Γ (.eq (.mul t₁ u₁) (.mul t₂ u₂)) :=
  eqTrans (congrMulLeft u₁ ht) (congrMulRight t₂ hu)

theorem ltRwLeft {t₁ t₂ : Term} (u : Term) (ht : D T Γ (.eq t₁ t₂)) :
    D T Γ (.imp (.lt t₁ u) (.lt t₂ u)) := by
  let z := freshVar u.vars
  have hz : z ∉ u.vars := freshVar_not_mem u.vars
  let p := L2.Form.lt (.var z) u
  have hsub := lift (T:=T) (Γ:=Γ) (.ax (.eqSubst z t₁ t₂ p trivial trivial))
  have hp1 : p.subst0 z t₁ = L2.Form.lt t₁ u := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem u z t₁ hz]
  have hp2 : p.subst0 z t₂ = L2.Form.lt t₂ u := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem u z t₂ hz]
  rw [hp1, hp2] at hsub
  exact mp hsub ht

theorem ltRwRight (t : Term) {u₁ u₂ : Term} (hu : D T Γ (.eq u₁ u₂)) :
    D T Γ (.imp (.lt t u₁) (.lt t u₂)) := by
  let z := freshVar t.vars
  have hz : z ∉ t.vars := freshVar_not_mem t.vars
  let p := L2.Form.lt t (.var z)
  have hsub := lift (T:=T) (Γ:=Γ) (.ax (.eqSubst z u₁ u₂ p trivial trivial))
  have hp1 : p.subst0 z u₁ = L2.Form.lt t u₁ := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem t z u₁ hz]
  have hp2 : p.subst0 z u₂ = L2.Form.lt t u₂ := by
    simp [p, L2.Form.subst0, Term.subst, term_subst_of_not_mem t z u₂ hz]
  rw [hp1, hp2] at hsub
  exact mp hsub hu

/-! ### Closed Numeral Arithmetic & Elementary PA Induction Lemmas -/

#print axioms congrAdd
#print axioms congrMul
#print axioms ltRwLeft
#print axioms ltRwRight
end L2Logic.ACA0.Context
