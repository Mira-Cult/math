import StockSponsorPRADelayedLogical

/-!
**Search terms** · source head inversion | seven unary logical clauses | principal formula and ordered premises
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

theorem unary_form {k : Nat} (j : Nat) (a : PR k) (v : Fin k → M) :
    eval (sourceUnary j a) v = node1M j (eval a v) := by
  rw [sourceUnary,fCons,incE,pairE,const_model,pushE,Equations.zero]; rfl

theorem binary_form {k : Nat} (j : Nat) (a b : PR k) (v : Fin k → M) :
    eval (sourceBinary j a b) v = node2M j (eval a v) (eval b v) := by
  rw [sourceBinary,fCons,seqPR,incE,pairE,const_model,pushE,pushE,Equations.zero]; rfl

set_option linter.unusedSimpArgs false in
theorem invert9 (p c L R : M) (tag : Aperture.PRA.head p = lit 9) (nz : p ≠ Z)
    (live : eval localPR (input4 p c L R) ≠ Z) :
    ∃ a X Y, eval localPR (input4 p c L R) = seqM (consN (node1M 3 a) X) Y ∧
      nth L 0 = X ∧ nth L 1 = consN a Y := by
  let v := input4 p c L R
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 9 :=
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
  obtain ⟨h1,q1⟩ := read_body _ _ _ live
  rw [q1] at live ⊢
  simp only [seqPR,pushE,unary_form,binary_form,read_head,read_tail,field_model,
    Equations.proj,v2,Equations.zero] at h1 ⊢
  exact ⟨_,_,_,rfl,rfl,(cons_eta _ h1).symm⟩

set_option linter.unusedSimpArgs false in
theorem invert10 (p c L R : M) (tag : Aperture.PRA.head p = lit 10) (nz : p ≠ Z)
    (live : eval localPR (input4 p c L R) ≠ Z) :
    ∃ a X Y, eval localPR (input4 p c L R) = seqM X (consN (node1M 3 a) Y) ∧
      nth L 0 = consN a X ∧ nth L 1 = Y := by
  let v := input4 p c L R
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 10 :=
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
  obtain ⟨h1,q1⟩ := read_body _ _ _ live
  rw [q1] at live ⊢
  simp only [seqPR,pushE,unary_form,binary_form,read_head,read_tail,field_model,
    Equations.proj,v2,Equations.zero] at h1 ⊢
  exact ⟨_,_,_,rfl,(cons_eta _ h1).symm,rfl⟩

set_option linter.unusedSimpArgs false in
theorem invert12 (p c L R : M) (tag : Aperture.PRA.head p = lit 12) (nz : p ≠ Z)
    (live : eval localPR (input4 p c L R) ≠ Z) :
    ∃ a b X Y, eval localPR (input4 p c L R) = seqM X (consN (node2M 4 a b) Y) ∧
      nth L 0 = consN a X ∧ nth L 1 = consN b Y := by
  let v := input4 p c L R
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 12 :=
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
  obtain ⟨h1,q1⟩ := read_body _ _ _ live
  rw [q1] at live ⊢
  obtain ⟨h2,q2⟩ := read_body _ _ _ live
  rw [q2] at live ⊢
  simp only [seqPR,pushE,unary_form,binary_form,read_head,read_tail,field_model,
    Equations.proj,v2,Equations.zero] at h1 h2 ⊢
  exact ⟨_,_,_,_,rfl,(cons_eta _ h1).symm,(cons_eta _ h2).symm⟩

set_option linter.unusedSimpArgs false in
theorem invert13 (p c L R : M) (tag : Aperture.PRA.head p = lit 13) (nz : p ≠ Z)
    (live : eval localPR (input4 p c L R) ≠ Z) :
    ∃ a b X Y, eval localPR (input4 p c L R) = seqM (consN (node2M 5 a b) X) Y ∧
      nth L 0 = consN a X ∧ nth L 1 = Y := by
  let v := input4 p c L R
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 13 :=
    StockD4InferStrict.tag4 p c L R _ tag nz
  change eval localPR v ≠ Z at live
  unfold localPR at live
  have e : eval localPR (input4 p c L R) = eval localPR v := rfl
  rw [e]
  unfold localPR
  simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg,const_model,
    StockStackGo.lit_eq,ite_true,ite_false] at live ⊢
  have q0 := wf_body _ _ _ _ live
  rw [q0] at live ⊢
  have q := (read_body _ _ _ live).2
  rw [q] at live ⊢
  obtain ⟨h1,q1⟩ := read_body _ _ _ live
  rw [q1] at live ⊢
  simp only [seqPR,pushE,unary_form,binary_form,read_head,read_tail,field_model,
    Equations.proj,v2,Equations.zero] at h1 ⊢
  exact ⟨_,_,_,_,rfl,(cons_eta _ h1).symm,rfl⟩

set_option linter.unusedSimpArgs false in
theorem invert14 (p c L R : M) (tag : Aperture.PRA.head p = lit 14) (nz : p ≠ Z)
    (live : eval localPR (input4 p c L R) ≠ Z) :
    ∃ a b X Y, eval localPR (input4 p c L R) = seqM (consN (node2M 5 a b) X) Y ∧
      nth L 0 = consN b X ∧ nth L 1 = Y := by
  let v := input4 p c L R
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 14 :=
    StockD4InferStrict.tag4 p c L R _ tag nz
  change eval localPR v ≠ Z at live
  unfold localPR at live
  have e : eval localPR (input4 p c L R) = eval localPR v := rfl
  rw [e]
  unfold localPR
  simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg,const_model,
    StockStackGo.lit_eq,ite_true,ite_false] at live ⊢
  have q0 := wf_body _ _ _ _ live
  rw [q0] at live ⊢
  have q := (read_body _ _ _ live).2
  rw [q] at live ⊢
  obtain ⟨h1,q1⟩ := read_body _ _ _ live
  rw [q1] at live ⊢
  simp only [seqPR,pushE,unary_form,binary_form,read_head,read_tail,field_model,
    Equations.proj,v2,Equations.zero] at h1 ⊢
  exact ⟨_,_,_,_,rfl,(cons_eta _ h1).symm,rfl⟩

set_option linter.unusedSimpArgs false in
theorem invert17 (p c L R : M) (tag : Aperture.PRA.head p = lit 17) (nz : p ≠ Z)
    (live : eval localPR (input4 p c L R) ≠ Z) :
    ∃ a b X Y, eval localPR (input4 p c L R) = seqM X (consN (node2M 6 a b) Y) ∧
      nth L 0 = X ∧ nth L 1 = consN a Y := by
  let v := input4 p c L R
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 17 :=
    StockD4InferStrict.tag4 p c L R _ tag nz
  change eval localPR v ≠ Z at live
  unfold localPR at live
  have e : eval localPR (input4 p c L R) = eval localPR v := rfl
  rw [e]
  unfold localPR
  simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg,const_model,
    StockStackGo.lit_eq,ite_true,ite_false] at live ⊢
  have q0 := wf_body _ _ _ _ live
  rw [q0] at live ⊢
  have q := (read_body _ _ _ live).2
  rw [q] at live ⊢
  obtain ⟨h1,q1⟩ := read_body _ _ _ live
  rw [q1] at live ⊢
  simp only [seqPR,pushE,unary_form,binary_form,read_head,read_tail,field_model,
    Equations.proj,v2,Equations.zero] at h1 ⊢
  exact ⟨_,_,_,_,rfl,rfl,(cons_eta _ h1).symm⟩

set_option linter.unusedSimpArgs false in
theorem invert18 (p c L R : M) (tag : Aperture.PRA.head p = lit 18) (nz : p ≠ Z)
    (live : eval localPR (input4 p c L R) ≠ Z) :
    ∃ a b X Y, eval localPR (input4 p c L R) = seqM X (consN (node2M 6 a b) Y) ∧
      nth L 0 = X ∧ nth L 1 = consN b Y := by
  let v := input4 p c L R
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 18 :=
    StockD4InferStrict.tag4 p c L R _ tag nz
  change eval localPR v ≠ Z at live
  unfold localPR at live
  have e : eval localPR (input4 p c L R) = eval localPR v := rfl
  rw [e]
  unfold localPR
  simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg,const_model,
    StockStackGo.lit_eq,ite_true,ite_false] at live ⊢
  have q0 := wf_body _ _ _ _ live
  rw [q0] at live ⊢
  have q := (read_body _ _ _ live).2
  rw [q] at live ⊢
  obtain ⟨h1,q1⟩ := read_body _ _ _ live
  rw [q1] at live ⊢
  simp only [seqPR,pushE,unary_form,binary_form,read_head,read_tail,field_model,
    Equations.proj,v2,Equations.zero] at h1 ⊢
  exact ⟨_,_,_,_,rfl,rfl,(cons_eta _ h1).symm⟩

#print axioms invert9
#print axioms invert12
#print axioms invert18
end StockSponsor.PRA.Delayed
