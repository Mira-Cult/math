import StockSponsorPRADelayedFork

/-!
**Search terms** · source head inversion | three binary logical clauses | principal formula and ordered premises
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
open StockIndexedSourcePRInferLocal (seqPR localPR orRefuse sourceUnary sourceBinary fCons)
open StockLegacyInitGate (equalEval)

set_option linter.unusedSimpArgs false in
theorem invert11 (p c L R : M) (tag : Aperture.PRA.head p = lit 11) (nz : p ≠ Z)
    (live : eval localPR (input4 p c L R) ≠ Z) :
    ∃ a b X Y, eval localPR (input4 p c L R) = seqM (consN (node2M 4 a b) X) Y ∧
      nth L 0 = X ∧ nth L 1 = consN a Y ∧
      nth R 0 = consN b X ∧ nth R 1 = Y := by
  let v := input4 p c L R
  have v3 : v 3 = R := rfl
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 11 :=
    StockD4InferStrict.tag4 p c L R _ tag nz
  change eval localPR v ≠ Z at live
  unfold localPR at live
  have e : eval localPR (input4 p c L R) = eval localPR v := rfl
  rw [e]
  unfold localPR
  simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg,const_model,
    StockStackGo.lit_eq,ite_true,ite_false] at live ⊢
  have q := (read_body _ _ _ live).2
  rw [q] at live ⊢
  have z := (read_body _ _ _ live).2
  rw [z] at live ⊢
  obtain ⟨h1,q1⟩ := read_body _ _ _ live
  rw [q1] at live ⊢
  obtain ⟨h2,q2⟩ := read_body _ _ _ live
  rw [q2] at live ⊢
  simp only [equalEval,seqPR,pushE,binary_form,read_head,read_tail,field_model,
    Equations.proj,v2,v3,Equations.zero] at h1 h2 live ⊢
  split at live <;> try contradiction
  split at live <;> try contradiction
  rename_i a b
  rw [ite_eq_left a,ite_eq_left b]
  refine ⟨_,_,_,_,rfl,?_,?_,?_,?_⟩
  · exact a
  · exact (cons_eta _ h1).symm
  · exact (cons_eta _ h2).symm
  · exact b.symm

set_option linter.unusedSimpArgs false in
theorem invert15 (p c L R : M) (tag : Aperture.PRA.head p = lit 15) (nz : p ≠ Z)
    (live : eval localPR (input4 p c L R) ≠ Z) :
    ∃ a b X Y, eval localPR (input4 p c L R) = seqM X (consN (node2M 5 a b) Y) ∧
      nth L 0 = X ∧ nth L 1 = consN a Y ∧
      nth R 0 = X ∧ nth R 1 = consN b Y := by
  let v := input4 p c L R
  have v3 : v 3 = R := rfl
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 15 :=
    StockD4InferStrict.tag4 p c L R _ tag nz
  change eval localPR v ≠ Z at live
  unfold localPR at live
  have e : eval localPR (input4 p c L R) = eval localPR v := rfl
  rw [e]
  unfold localPR
  simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg,const_model,
    StockStackGo.lit_eq,ite_true,ite_false] at live ⊢
  have q := (read_body _ _ _ live).2
  rw [q] at live ⊢
  have z := (read_body _ _ _ live).2
  rw [z] at live ⊢
  obtain ⟨h1,q1⟩ := read_body _ _ _ live
  rw [q1] at live ⊢
  obtain ⟨h2,q2⟩ := read_body _ _ _ live
  rw [q2] at live ⊢
  simp only [equalEval,seqPR,pushE,binary_form,read_head,read_tail,field_model,
    Equations.proj,v2,v3,Equations.zero] at h1 h2 live ⊢
  split at live <;> try contradiction
  split at live <;> try contradiction
  rename_i a b
  rw [ite_eq_left a,ite_eq_left b]
  refine ⟨_,_,_,_,rfl,?_,?_,?_,?_⟩
  · rfl
  · exact (cons_eta _ h1).symm
  · exact a.symm
  · rw [b]; exact (cons_eta _ h2).symm

set_option linter.unusedSimpArgs false in
theorem invert16 (p c L R : M) (tag : Aperture.PRA.head p = lit 16) (nz : p ≠ Z)
    (live : eval localPR (input4 p c L R) ≠ Z) :
    ∃ a b X Y, eval localPR (input4 p c L R) = seqM (consN (node2M 6 a b) X) Y ∧
      nth L 0 = consN a X ∧ nth L 1 = Y ∧
      nth R 0 = consN b X ∧ nth R 1 = Y := by
  let v := input4 p c L R
  have v3 : v 3 = R := rfl
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 16 :=
    StockD4InferStrict.tag4 p c L R _ tag nz
  change eval localPR v ≠ Z at live
  unfold localPR at live
  have e : eval localPR (input4 p c L R) = eval localPR v := rfl
  rw [e]
  unfold localPR
  simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg,const_model,
    StockStackGo.lit_eq,ite_true,ite_false] at live ⊢
  have q := (read_body _ _ _ live).2
  rw [q] at live ⊢
  have z := (read_body _ _ _ live).2
  rw [z] at live ⊢
  obtain ⟨h1,q1⟩ := read_body _ _ _ live
  rw [q1] at live ⊢
  obtain ⟨h2,q2⟩ := read_body _ _ _ live
  rw [q2] at live ⊢
  simp only [equalEval,seqPR,pushE,binary_form,read_head,read_tail,field_model,
    Equations.proj,v2,v3,Equations.zero] at h1 h2 live ⊢
  split at live <;> try contradiction
  split at live <;> try contradiction
  rename_i a b
  rw [ite_eq_left a,ite_eq_left b]
  refine ⟨_,_,_,_,rfl,?_,?_,?_,?_⟩
  · exact (cons_eta _ h1).symm
  · rfl
  · rw [a]; exact (cons_eta _ h2).symm
  · exact b.symm

#print axioms invert11
#print axioms invert15
#print axioms invert16
end StockSponsor.PRA.Delayed
