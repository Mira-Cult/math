import StockPRAStackGo

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockStackTick
open Bridge Code
open StockStackGo (n0 n1 n2 go_decreases_any out_job f_ite unary_model)
open StockWordFields (field_model match_model push_model tail_model)
open StockPairRaw (cons_eta)
open StockBoundedFold (out_cons)
open StockStackScore (score scorePR score_exact score_least node2_model node3_model)
open StockWorkWeight (job afterBind)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRScaffold (tailPR)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

abbrev workCost (w : M) := StockStackGo.Q w

theorem act_decreases {k : Nat} (w r d : PR k) (a : Fin k → M) :
    S (workCost (F (eval (StockSponsor.Number.act w r d) a))) ≤ₚ score (eval w a) ⊕ₚ workCost (eval r a) := by
  unfold StockSponsor.Number.act score
  simp only [match_model,pairE,push_model,node2_model,node3_model,unary_model,field_model,tail_model,
    oneE,Equations.zero,f_ite,fstPair]
  let t := n0 (eval w a)
  by_cases h0 : t = lit 0
  · rw [ite_eq_left h0,ite_eq_left h0]
    have e := go_decreases_any (field w 1) (field w 2) r d a
    rw [field_model] at e
    exact e
  rw [ite_eq_right h0,ite_eq_right h0]
  by_cases h1 : t = lit 1
  · rw [ite_eq_left h1,ite_eq_left h1]
    have z : O ⊕ₚ workCost (eval r a) = S (workCost (eval r a)) := by rw [O,addSucc,addZero]
    rw [z]
    exact leR _
  rw [ite_eq_right h1,ite_eq_right h1]
  by_cases h2 : t = lit 2
  · rw [ite_eq_left h2,ite_eq_left h2]
    have z : O ⊕ₚ workCost (eval r a) = S (workCost (eval r a)) := by rw [O,addSucc,addZero]
    rw [z]
    exact leR _
  rw [ite_eq_right h2,ite_eq_right h2]
  by_cases h3 : t = lit 3
  · rw [ite_eq_left h3,ite_eq_left h3]
    have z : O ⊕ₚ workCost (eval r a) = S (workCost (eval r a)) := by rw [O,addSucc,addZero]
    rw [z]
    exact leR _
  rw [ite_eq_right h3,ite_eq_right h3]
  by_cases h4 : t = lit 4
  · rw [ite_eq_left h4,ite_eq_left h4]
    have z : O ⊕ₚ workCost (eval r a) = S (workCost (eval r a)) := by rw [O,addSucc,addZero]
    rw [z]
    exact leR _
  rw [ite_eq_right h4,ite_eq_right h4]
  by_cases h5 : t = lit 5
  · rw [ite_eq_left h5,ite_eq_left h5]
    have z : O ⊕ₚ workCost (eval r a) = S (workCost (eval r a)) := by rw [O,addSucc,addZero]
    rw [z]
    exact leR _
  rw [ite_eq_right h5,ite_eq_right h5]
  by_cases h6 : t = lit 6
  · rw [ite_eq_left h6,ite_eq_left h6]
    have z : O ⊕ₚ workCost (eval r a) = S (workCost (eval r a)) := by rw [O,addSucc,addZero]
    rw [z]
    exact leR _
  rw [ite_eq_right h6,ite_eq_right h6]
  change S (StockStackGo.Q (consN (StockStackScore.work (n1 (eval w a))
    (consN (n0 (eval d a)) (n2 (eval w a)))) (eval r a))) ≤ₚ _
  rw [out_job, afterBind, addSucc]
  exact leR _

theorem tick_decreases (s : M) (h : F s ≠ Z) :
    S (workCost (F (at1 StockSponsor.Number.tick s))) ≤ₚ workCost (F s) := by
  let a := push s Fin.elim0
  let b := one first (PR.proj (0 : Fin 1))
  have w : eval b a = F s := by change eval (one first (PR.proj (0 : Fin 1))) a = F s; rw [oneE,Equations.proj]; rfl
  change S (workCost (F (eval StockSponsor.Number.tick a))) ≤ₚ _
  rw [StockSponsor.Number.tick,chooseE,w,condNZ h]
  have e := act_decreases (field b 0) (one tailPR b) (one second (.proj 0)) a
  have fh : eval (field b 0) a = n0 (F s) := by rw [field_model,w]
  have ft : eval (one tailPR b) a = tail (F s) := by rw [oneE,w,tail_model]
  rw [fh,ft] at e
  have cs := cons_eta (F s) h
  have q : workCost (F s) = score (n0 (F s)) ⊕ₚ workCost (tail (F s)) := by
    conv => lhs; rw [← cs]
    unfold workCost StockStackGo.Q
    rw [out_cons scorePR,score_exact]
    rfl
  rw [← q] at e
  exact e

theorem tick_freeze (s : M) (h : F s = Z) : at1 StockSponsor.Number.tick s = s := by
  let a := push s Fin.elim0
  have w : eval (one first (PR.proj (0 : Fin 1))) a = F s := by rw [oneE,Equations.proj]; rfl
  change eval StockSponsor.Number.tick a = s
  rw [StockSponsor.Number.tick,chooseE,w,h,condZ,Equations.proj]
  rfl

#print axioms tick_decreases
#print axioms tick_freeze
end Aperture.PRA.StockStackTick
