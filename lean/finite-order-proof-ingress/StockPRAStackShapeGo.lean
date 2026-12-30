import StockPRAStackEffect

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockStackShapeGo
open Bridge Code
open StockStackEffect (roster roster_cons depth depth_cons raw_effect job_effect)
open StockStackGo (n0 n1 n2 n3 f_ite unary_model lit_eq)
open StockStackScore (work single withOne withTwo node2_model)
open StockWordFields (match_model field_model tail_model push_model const_model)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

omit [Model M] in
theorem g_ite (c : Prop) [Decidable c] (x y : M) :
    G (if c then x else y) = if c then G x else G y := by
  by_cases e : c <;> simp only [e,ite_true,ite_false]

theorem asm1 (h : M) : at2 StockStackEffect.effectPR (S (S (S h))) (single 1) = S (S h) := by
  rw [raw_effect,condS]
  simp [single,StockWordFields.nth,StockWordFields.tailN,headCons,lit_eq,predS,condS]

theorem asm2 (x h : M) : at2 StockStackEffect.effectPR (S (S h)) (withOne 2 x) = S (S h) := by
  rw [raw_effect,condS]
  simp [withOne,StockWordFields.nth,StockWordFields.tailN,headCons,lit_eq,predS,condS]

theorem asm3 (x h : M) : at2 StockStackEffect.effectPR (S (S (S h))) (withOne 3 x) = S (S h) := by
  rw [raw_effect,condS]
  simp [withOne,StockWordFields.nth,StockWordFields.tailN,headCons,lit_eq,predS,condS]

theorem asm4 (h : M) : at2 StockStackEffect.effectPR (S (S h)) (single 4) = S (S h) := by
  rw [raw_effect,condS]
  simp [single,StockWordFields.nth,StockWordFields.tailN,headCons,lit_eq,predS,condS]

theorem asm5 (x h : M) : at2 StockStackEffect.effectPR (S (S (S h))) (withOne 5 x) = S (S h) := by
  rw [raw_effect,condS]
  simp [withOne,StockWordFields.nth,StockWordFields.tailN,headCons,lit_eq,predS,condS]

theorem asm6 (h : M) : at2 StockStackEffect.effectPR (S (S (S h))) (single 6) = S (S h) := by
  rw [raw_effect,condS]
  simp [single,StockWordFields.nth,StockWordFields.tailN,headCons,lit_eq,predS,condS]

theorem asm7 (x g h : M) : at2 StockStackEffect.effectPR (S (S h)) (withTwo 7 x g) = S (S h) := by
  rw [raw_effect,condS]
  simp [withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,lit_eq,predS,condS]

/-- Every concrete current go row, not an abstract source AST, conserves
the exact eventual result depth of the pending owned work prefix. -/
theorem go_shape_any {k : Nat} (x g r d : PR k) (a : Fin k → M) :
    let t := eval (StockSponsor.Number.go x g r d) a
    roster (F t) (S (depth (G t))) =
      roster (eval r a) (S (S (depth (eval d a)))) := by
  unfold StockSponsor.Number.go
  simp only [match_model,pairE,push_model,node2_model,unary_model,const_model,field_model,tail_model,
    oneE,Equations.zero,f_ite,g_ite,fstPair,sndPair]
  have work_expand (p q : M) : work p q = withTwo 0 p q := rfl
  let op := n0 (eval x a)
  by_cases h0 : op = lit 0
  · rw [ite_eq_left h0,ite_eq_left h0]
    rw [depth_cons]
  rw [ite_eq_right h0,ite_eq_right h0]
  by_cases h1 : op = lit 1
  · rw [ite_eq_left h1,ite_eq_left h1]
    rw [depth_cons]
  rw [ite_eq_right h1,ite_eq_right h1]
  by_cases h2 : op = lit 2
  · rw [ite_eq_left h2,ite_eq_left h2,show consN (lit 1) (Z : M) = single 1 from rfl]
    simp only [← work_expand,roster_cons,job_effect,asm1]
  rw [ite_eq_right h2,ite_eq_right h2]
  by_cases h3 : op = lit 3
  · rw [ite_eq_left h3,ite_eq_left h3]
    rw [depth_cons]
  rw [ite_eq_right h3,ite_eq_right h3]
  by_cases h4 : op = lit 4
  · rw [ite_eq_left h4,ite_eq_left h4]
    simp only [← work_expand,roster_cons,job_effect,asm2]
  rw [ite_eq_right h4,ite_eq_right h4]
  by_cases h5 : op = lit 5
  · rw [ite_eq_left h5,ite_eq_left h5]
    simp only [← work_expand,roster_cons,job_effect,asm3]
  rw [ite_eq_right h5,ite_eq_right h5]
  by_cases h6 : op = lit 6
  · rw [ite_eq_left h6,ite_eq_left h6]
    rw [depth_cons]
  rw [ite_eq_right h6,ite_eq_right h6]
  by_cases h7 : op = lit 7
  · rw [ite_eq_left h7,ite_eq_left h7,show consN (lit 4) (Z : M) = single 4 from rfl]
    simp only [← work_expand,roster_cons,job_effect,asm4]
  rw [ite_eq_right h7,ite_eq_right h7]
  by_cases h8 : op = lit 8
  · rw [ite_eq_left h8,ite_eq_left h8]
    simp only [← work_expand,roster_cons,job_effect,asm5]
  rw [ite_eq_right h8,ite_eq_right h8]
  by_cases h9 : op = lit 9
  · rw [ite_eq_left h9,ite_eq_left h9,show consN (lit 6) (Z : M) = single 6 from rfl]
    simp only [← work_expand,roster_cons,job_effect,asm6]
  rw [ite_eq_right h9,ite_eq_right h9]
  by_cases h10 : op = lit 10
  · rw [ite_eq_left h10,ite_eq_left h10]
    simp only [← work_expand,roster_cons,job_effect,asm7]
  rw [ite_eq_right h10,ite_eq_right h10]
  by_cases h11 : op = lit 11
  · rw [ite_eq_left h11,ite_eq_left h11]
    simp only [← work_expand,roster_cons,job_effect]
  rw [ite_eq_right h11,ite_eq_right h11]
  by_cases endTag : n0 (n0 (eval g a)) = lit 1
  · rw [ite_eq_left endTag,ite_eq_left endTag]
    change roster (consN (work _ _) (eval r a)) _ = _
    rw [roster_cons,job_effect]
  · rw [ite_eq_right endTag,ite_eq_right endTag,depth_cons]

#print axioms go_shape_any
end Aperture.PRA.StockStackShapeGo
