import StockSponsorPRADelayedRemap

/-!
**Search terms** · ordered structural inversion | source weakening | duplicate head | contraction
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

open StockWordFields (nth const_model field_model)
open StockModelCutInference (seqM)
open StockModelCutInferRow (input4)
open StockD4InferChildEquation (childTable)
open StockModelSourceGrammar (Parsed cannot_zero)
open StockIndexedSourcePRInferLocal (seqPR localPR wfGuard orRefuse)
open StockLegacyInitGate (equalEval)

def inserted (s : Bool) (a X Y : M) :=
  if s then seqM X (consN a Y) else seqM (consN a X) Y

def PreFrame (s : Bool) (j : Nat) (l a X Y : M) : Prop :=
  nth l 0 = (if s || j == 0 then X else consN a (consN a X)) ∧
  nth l 1 = (if !s || j == 0 then Y else consN a (consN a Y))

theorem read_body {k : Nat} (a b : PR k) (v : Fin k → M) (h : eval (orRefuse a b) v ≠ Z) :
    eval a v ≠ Z ∧ eval (orRefuse a b) v = eval b v := by
  by_cases e : eval a v = Z
  · exact False.elim (h (StockD4InferStrict.stopRead _ _ _ e))
  · exact ⟨e,by rw [orRefuse,chooseE,condNZ e]⟩

theorem wf_body {k : Nat} (a b d : PR k) (v : Fin k → M) (h : eval (wfGuard a b d) v ≠ Z) :
    eval (wfGuard a b d) v = eval d v := by
  unfold wfGuard at *
  rw [equalEval,Equations.zero] at h ⊢
  split <;> simp_all only [ite_false,ite_true,ne_eq,not_true_eq_false]

theorem read_head {k : Nat} (q : PR k) (v : Fin k → M) :
    eval (StockIndexedSourcePRInferLocal.head q) v = Aperture.PRA.head (eval q v) := by
  rw [StockIndexedSourcePRInferLocal.head,oneE,oneE,fE,predE]; rfl

theorem read_tail {k : Nat} (q : PR k) (v : Fin k → M) :
    eval (StockIndexedSourcePRInferLocal.tail q) v = tail (eval q v) := by
  rw [StockIndexedSourcePRInferLocal.tail,oneE,oneE,gE,predE]; rfl

theorem duplicate (X : M) (e : X ≠ Z) (h : tail X ≠ Z)
    (eq : Aperture.PRA.head X = Aperture.PRA.head (tail X)) :
    X = consN (Aperture.PRA.head X) (consN (Aperture.PRA.head X) (tail (tail X))) := by
  conv => rhs; arg 2; rw [eq,cons_eta _ h]
  exact (cons_eta _ e).symm

set_option linter.unusedSimpArgs false in
theorem structural_infer (p c L R : M) (j : Nat) (s : Bool) (h : j < 2)
    (tag : Aperture.PRA.head p = lit (2 + 2*j + s.toNat)) (nz : p ≠ Z)
    (live : eval localPR (input4 p c L R) ≠ Z) :
    ∃ a X Y, eval localPR (input4 p c L R) = inserted s a X Y ∧ PreFrame s j L a X Y := by
  let v := input4 p c L R
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit (2 + 2*j + s.toNat) :=
    StockD4InferStrict.tag4 p c L R _ tag nz
  change eval localPR v ≠ Z at live
  change ∃ a X Y, eval localPR v = inserted s a X Y ∧ PreFrame s j L a X Y
  unfold localPR at live ⊢
  have tags : j = 0 ∨ j = 1 := by omega
  rcases tags with rfl|rfl <;> cases s <;>
    simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg,const_model,
      StockStackGo.lit_eq,ite_true,ite_false,Bool.toNat,Nat.mul_zero,Nat.mul_one] at live ⊢
  all_goals try (have q := wf_body _ _ _ _ live; rw [q] at live ⊢)
  all_goals (have q := (read_body _ _ _ live).2; rw [q] at live ⊢)
  · simp only [seqPR,pushE,field_model,Equations.proj,v2,Equations.zero]
    exact ⟨_,_,_,rfl,rfl,rfl⟩
  · simp only [seqPR,pushE,field_model,Equations.proj,v2,Equations.zero]
    exact ⟨_,_,_,rfl,rfl,rfl⟩
  all_goals
    have e := (read_body _ _ _ live).1
    (have q := (read_body _ _ _ live).2; rw [q] at live ⊢)
    have ne := (read_body _ _ _ live).1
    (have q := (read_body _ _ _ live).2; rw [q] at live ⊢)
    simp only [equalEval,read_head,read_tail,field_model,Equations.proj,v2,Equations.zero,
      seqPR,pushE] at e ne live ⊢
    split at live <;> try contradiction
    rename_i eq
    rw [ite_eq_left eq]
  · exact ⟨_,_,_,rfl,duplicate _ e ne eq,rfl⟩
  · exact ⟨_,_,_,rfl,rfl,duplicate _ e ne eq⟩

#print axioms structural_infer
end StockSponsor.PRA.Delayed
