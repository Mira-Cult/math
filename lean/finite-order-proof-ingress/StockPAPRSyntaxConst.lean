import StockModelStandardPart
import SourceProofTransport.Indexed.StockIndexedSourcePRInferTheory
import StockPRAStockFields

/-! Fixed original source literals are model constants even at an
arbitrary model input. Prove circuit independence first, then use
eval_lit on a standard input; no huge raw numeral is reduced. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Aperture.PRA.StockPAPRSyntaxConst
open Bridge Code
open StockModelStandardPart (eval_lit)
open StockWordFields (const_model push_model)
open StockIndexedSourcePRInferTheory (litNode numConst tmConst fmConst fmConstExact)
open StockIndexedSourcePRNumTransform (buildNode)
open StockIndexedUnifiedPRPaint (pushPR)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (form)
open Z3Source (NumTm Tm Fm)
variable {M : Type} [Ops M] [Model M]

theorem litNode_congr {k : Nat} (n : Nat) (qs : List (PR k)) (v w : Fin k → M)
    (h : ∀ q ∈ qs, eval q v = eval q w) :
    eval (litNode n qs) v = eval (litNode n qs) w := by
  have f : eval (qs.foldr pushPR .zero) v = eval (qs.foldr pushPR .zero) w := by
    induction qs with
    | nil => simp only [List.foldr,Equations.zero]
    | cons q qs ih =>
      simp only [List.foldr,push_model,h q (List.Mem.head _),ih (fun q e => h q (.tail _ e))]
  simp only [litNode,buildNode,incE,pairE,const_model,f]

theorem num_congr {k : Nat} (a : NumTm) (v w : Fin k → M) :
    eval (numConst a) v = eval (numConst a) w := by
  induction a with
  | var i =>
    apply litNode_congr
    intro q h
    have e := List.mem_singleton.mp h
    subst q
    rw [const_model,const_model]
  | zero =>
    apply litNode_congr
    intro q h
    simp at h
  | succ a ih =>
    apply litNode_congr
    intro q h
    have e := List.mem_singleton.mp h
    subst q
    exact ih
  | add a b ih jh | mul a b ih jh =>
    apply litNode_congr
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ih
    · exact jh

theorem tm_congr {k : Nat} (a : Tm) (v w : Fin k → M) :
    eval (tmConst a) v = eval (tmConst a) w := by
  cases a with
  | num a =>
    apply litNode_congr
    intro q h
    have e := List.mem_singleton.mp h
    subst q
    exact num_congr a v w
  | setVar s i =>
    apply litNode_congr
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rw [const_model,const_model]

theorem fm_congr {k : Nat} (a : Fm) (v w : Fin k → M) :
    eval (fmConst a) v = eval (fmConst a) w := by
  induction a with
  | bot =>
    apply litNode_congr
    intro q h
    simp at h
  | eq s a b | mem s a b =>
    apply litNode_congr
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · rw [const_model,const_model]
    · exact tm_congr a v w
    · exact tm_congr b v w
  | neg a ih =>
    apply litNode_congr
    intro q h
    have e := List.mem_singleton.mp h
    subst q
    exact ih
  | imp a b ih jh | and a b ih jh | or a b ih jh =>
    apply litNode_congr
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ih
    · exact jh
  | all s a ih | ex s a ih =>
    apply litNode_congr
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · rw [const_model,const_model]
    · exact ih

theorem model {k : Nat} (a : Fm) (u : Fin k → M) :
    eval (fmConst a) u = lit (form a) := by
  let v : Fin k → Nat := fun _ => 0
  calc
    _ = eval (fmConst a) (fun i => lit (v i)) := fm_congr a _ _
    _ = lit ((fmConst a).eval v) := eval_lit _ v
    _ = _ := congrArg lit (fmConstExact a v)

#print axioms num_congr
#print axioms tm_congr
#print axioms fm_congr
#print axioms model
end Aperture.PRA.StockPAPRSyntaxConst
