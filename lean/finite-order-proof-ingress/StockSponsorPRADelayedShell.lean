import StockSponsorPRADelayedLayout

/-!
**Search terms** · propositional shell | ordered proof builder | signed negation | conjunction | exact layout budget | checked PR subprogram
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

open StockD4CodeHeader (mkPR packed)
open StockIndexedUnifiedPRScaffold (valuePR)
open Aperture.Code (constant)
open StockSponsor.Static (Rep)

inductive Shell where
  | tip (ids cost : PR 1) (useRight : Bool)
  | deny (slot : PR 1) (next : Shell)
  | affirm (slot : PR 1) (next : Shell)
  | split (slot : PR 1) (next : Shell)
  | offer (slot : PR 1) (first second : Shell)
  | custom (price : PR 1) (program : PR 4)

namespace Shell

def denyPR : PR 1 := (Rep.StockSponsor_denyOut (u:=fun _ : Unit => 0)).out.pr
def affirmPR : PR 1 := (Rep.StockSponsor_affirmOut (u:=fun _ : Unit => 0)).out.pr

def bill : Shell → PR 1
  | .tip ids v _ => pNode1 7 (pNode2 11 ids v)
  | .deny j c => pNode1 7 (pNode2 10 (pNode2 4 denyPR (pNode1 0 j)) c.bill)
  | .affirm j c => pNode1 7 (pNode2 10 (pNode2 4 affirmPR (pNode1 0 j)) c.bill)
  | .split j c => pNode1 7 (pNode2 9 (pNode1 0 j) (pNode1 3 (pNode1 12 c.bill)))
  | .offer j l r => pNode1 7 (pNode2 9 (pNode2 4
      (pNode2 9 (pNode1 0 (constant 0)) (pNode1 0 (constant 1)))
      (pNode2 2 (pNode1 3 l.bill) (pNode1 3 r.bill))) (pNode1 0 j))
  | .custom price _ => price

def emit {k : Nat} (w l r : PR k) : Shell → PR k → PR k
  | .tip ids v side, D =>
    let c := if side then r else l
    mkPR D (one (bill (.tip ids v side)) w) (pNode3 0 (one ids w) (field c 1) c)
  | .deny j c, D =>
    let i := one j w
    let a := field (field (valuePR i D) 1) 1
    mkPR D (one (bill (.deny j c)) w) (pNode3 5 i a
      (emit w l r c (pushPR (pNode1 18 a) D)))
  | .affirm j c, D =>
    let i := one j w
    let a := field (field (valuePR i D) 1) 1
    mkPR D (one (bill (.affirm j c)) w) (pNode3 6 i a
      (emit w l r c (pushPR (pNode1 17 a) D)))
  | .split j c, D =>
    let i := one j w
    let t := field (valuePR i D) 1
    let a := field t 1
    let b := field t 2
    mkPR D (one (bill (.split j c)) w) (pNode4 2 i a b
      (emit w l r c (pushPR (pNode1 17 a) (pushPR (pNode1 17 b) D))))
  | .offer j u v, D =>
    let i := one j w
    let t := field (valuePR i D) 1
    let a := field t 1
    let b := field t 2
    mkPR D (one (bill (.offer j u v)) w) (pNode5 3 i a b
      (emit w l r u (pushPR (pNode1 18 a) D))
      (emit w l r v (pushPR (pNode1 18 b) D)))
  | .custom _ program, D => StockIndexedSourcePRSubst.four program w l r D

def Good (s : Shell) (w l r D : M) : Prop :=
  ∀ ⦃k : Nat⦄ (x y z q : PR k) (v : Fin k → M), eval x v = w → eval y v = l → eval z v = r →
    eval q v = D →
    at2 baseOk (eval (emit x y z s q) v) D = O ∧ plan (eval (emit x y z s q) v) = at1 s.bill w

variable {w l r D a b : M} {j : PR 1} {s t : Shell}

theorem leaf {ids cost : PR 1} {side : Bool} {T : M}
    (ok : at2 baseOk (if side then r else l) T = O)
    (v : at1 cost w = plan (if side then r else l)) (h : Routes (at1 ids w) D T) :
    Good (.tip ids cost side) w l r D := by
  intro k x y z q g ex ey ez eq
  have pick : eval (if side then z else y) g = if side then r else l := by
    cases side <;> assumption
  have e : at1 (bill (.tip ids cost side)) w = thinM (at1 ids w) (plan (if side then r else l)) := by
    rw [← v]; unfold at1; rw [bill,pNode1E,pNode2E]; rfl
  rw [emit,packed,pNode3E,oneE,oneE,fieldE,pick,ex,eq,e,plan_mk]
  exact ⟨thin_here _ _ _ _ h ok,rfl⟩

theorem deny_ok (hit : at1 j w <ₚ at1 lenPR D ∧ valAtM (at1 j w) D = sPosM (eNegM a))
    (child : Good s w l r (consN (sNegM a) D)) : Good (.deny j s) w l r D := by
  intro k x y z q g ex ey ez eq
  have e : at1 (bill (.deny j s)) w = extendM (at1 j w) denyOutM (at1 s.bill w) := by
    have meth : at1 denyPR w = denyOutM := Rep_StockSponsor_denyOut_M _
    rw [← meth]; unfold at1; rw [bill,pNode1E,pNode2E,pNode2E,pNode1E]; rfl
  let sub := pushPR (pNode1 18 (field (field (valuePR (one j x) q) 1) 1)) q
  have payload : eval (field (field (valuePR (one j x) q) 1) 1) g = a := by
    rw [fieldE,fieldE,StockRawAppend.value_model,oneE,ex,eq]
    change fieldM (fieldM (valAtM (at1 j w) D) 1) 1 = _
    rw [hit.2,sPosM,eNegM,fieldM_node1_1,fieldM_node1_1]
  obtain ⟨ok,price⟩ := child x y z sub g ex ey ez (by unfold sub; rw [pushE,pNode1E,payload,eq]; rfl)
  let c := eval (emit x y z s sub) g
  rw [emit,packed,pNode3E,payload,oneE,oneE,eq,ex,plan_mk,e]
  refine ⟨base_intro (planReserveM_nz _) ?_,rfl⟩
  rw [chosen,instr_mk,fieldM_node3_0]
  simp [table,StockD4CodeMux.branches,StockD4CodeMux.select,lit_eq_iff]
  apply (StockD4CodeSigned.negate_eval _ _ _ _ _).mpr
  rw [instr_mk,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,frame_mk,plan_mk,
    StockD4CodeSigned.methodP]
  let ins := node3M 5 (at1 j w) a c
  refine ⟨hit,⟨leTrans (lt_node3_3 5 _ _ c) (leTrans (leStep ins) (lt_node3_3 201 _ _ ins)),ok⟩,?_⟩
  rw [← price]

theorem affirm_ok (hit : at1 j w <ₚ at1 lenPR D ∧ valAtM (at1 j w) D = sNegM (eNegM a))
    (child : Good s w l r (consN (sPosM a) D)) : Good (.affirm j s) w l r D := by
  intro k x y z q g ex ey ez eq
  have e : at1 (bill (.affirm j s)) w = extendM (at1 j w) affirmOutM (at1 s.bill w) := by
    have meth : at1 affirmPR w = affirmOutM := Rep_StockSponsor_affirmOut_M _
    rw [← meth]; unfold at1; rw [bill,pNode1E,pNode2E,pNode2E,pNode1E]; rfl
  let sub := pushPR (pNode1 17 (field (field (valuePR (one j x) q) 1) 1)) q
  have payload : eval (field (field (valuePR (one j x) q) 1) 1) g = a := by
    rw [fieldE,fieldE,StockRawAppend.value_model,oneE,ex,eq]
    change fieldM (fieldM (valAtM (at1 j w) D) 1) 1 = _
    rw [hit.2,sNegM,eNegM,fieldM_node1_1,fieldM_node1_1]
  obtain ⟨ok,price⟩ := child x y z sub g ex ey ez (by unfold sub; rw [pushE,pNode1E,payload,eq]; rfl)
  let c := eval (emit x y z s sub) g
  rw [emit,packed,pNode3E,payload,oneE,oneE,eq,ex,plan_mk,e]
  refine ⟨base_intro (planReserveM_nz _) ?_,rfl⟩
  rw [chosen,instr_mk,fieldM_node3_0]
  simp [table,StockD4CodeMux.branches,StockD4CodeMux.select,lit_eq_iff]
  apply (StockD4CodeSigned.negate_eval _ _ _ _ _).mpr
  rw [instr_mk,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,frame_mk,plan_mk,
    StockD4CodeSigned.methodN]
  let ins := node3M 6 (at1 j w) a c
  refine ⟨hit,⟨leTrans (lt_node3_3 6 _ _ c) (leTrans (leStep ins) (lt_node3_3 201 _ _ ins)),ok⟩,?_⟩
  rw [← price]

theorem split_ok (hit : at1 j w <ₚ at1 lenPR D ∧ valAtM (at1 j w) D = sPosM (eConjM a b))
    (hl : Good s w l r (consN (sPosM a) (consN (sPosM b) D))) :
    Good (.split j s) w l r D := by
  intro k x y z q g ex ey ez eq
  have e : at1 (bill (.split j s)) w = splitAtM (at1 j w) (at1 s.bill w) := by
    unfold at1; simp only [bill,pNode1E,pNode2E]; rfl
  let f := field (valuePR (one j x) q) 1
  have key : eval f g = node2M 11 a b := by
    unfold f; rw [fieldE,StockRawAppend.value_model,oneE,ex,eq]
    change fieldM (valAtM (at1 j w) D) 1 = _
    rw [hit.2,sPosM,fieldM_node1_1]; rfl
  have ea : eval (field f 1) g = a := by rw [fieldE,key,fieldM_node2_1]
  have eb : eval (field f 2) g = b := by rw [fieldE,key,fieldM_node2_2]
  let d := pushPR (pNode1 17 (field f 1)) (pushPR (pNode1 17 (field f 2)) q)
  obtain ⟨ok,pc⟩ := hl x y z d g ex ey ez (by unfold d; rw [pushE,pushE,pNode1E,pNode1E,ea,eb,eq]; rfl)
  let c := eval (emit x y z s d) g
  rw [emit,packed,pNode4E,ea,eb,oneE,oneE,eq,ex,plan_mk,e]
  refine ⟨base_intro (planReserveM_nz _) ?_,rfl⟩
  rw [chosen,instr_mk,fieldM_node4_0]
  simp [table,StockD4CodeMux.branches,StockD4CodeMux.select,lit_eq_iff]
  apply (StockD4CodeSigned.split_eval _ _).mpr
  rw [instr_mk,fieldM_node4_1,fieldM_node4_2,fieldM_node4_3,fieldM_node4_4,frame_mk,plan_mk]
  let ins := node4M 2 (at1 j w) a b c
  have lt : c <ₚ ins := by
    have h := fieldM_lt_any (show ins ≠ Z from Equations.nz _) 4
    unfold ins at h; rwa [fieldM_node4_4] at h
  refine ⟨hit,⟨leTrans lt (leTrans (leStep ins) (lt_node3_3 201 _ _ ins)),ok⟩,
    ?_⟩
  rw [← pc]

theorem offer_ok (hit : at1 j w <ₚ at1 lenPR D ∧ valAtM (at1 j w) D = sNegM (eConjM a b))
    (hl : Good s w l r (consN (sNegM a) D)) (hr : Good t w l r (consN (sNegM b) D)) :
    Good (.offer j s t) w l r D := by
  intro k x y z q g ex ey ez eq
  have e : at1 (bill (.offer j s t)) w = offerM (at1 j w) (at1 s.bill w) (at1 t.bill w) := by
    unfold at1; simp only [bill,pNode1E,pNode2E,constE]; rfl
  let f := field (valuePR (one j x) q) 1
  have key : eval f g = node2M 11 a b := by
    unfold f; rw [fieldE,StockRawAppend.value_model,oneE,ex,eq]
    change fieldM (valAtM (at1 j w) D) 1 = _
    rw [hit.2,sNegM,fieldM_node1_1]; rfl
  have ea : eval (field f 1) g = a := by rw [fieldE,key,fieldM_node2_1]
  have eb : eval (field f 2) g = b := by rw [fieldE,key,fieldM_node2_2]
  let d := pushPR (pNode1 18 (field f 1)) q
  let h := pushPR (pNode1 18 (field f 2)) q
  obtain ⟨ok,pc⟩ := hl x y z d g ex ey ez (by unfold d; rw [pushE,pNode1E,ea,eq]; rfl)
  obtain ⟨ok',pc'⟩ := hr x y z h g ex ey ez (by unfold h; rw [pushE,pNode1E,eb,eq]; rfl)
  let c' := eval (emit x y z t h) g
  let c := eval (emit x y z s d) g
  rw [emit,packed,pNode5E,ea,eb,oneE,oneE,eq,ex,plan_mk,e]
  refine ⟨base_intro (planReserveM_nz _) ?_,rfl⟩
  rw [chosen,instr_mk,fieldM_node5_0]
  simp [table,StockD4CodeMux.branches,StockD4CodeMux.select,lit_eq_iff]
  apply (StockD4CodeSigned.offer_eval _ _).mpr
  rw [instr_mk,fieldM_node5_1,fieldM_node5_2,fieldM_node5_3,fieldM_node5_4,fieldM_node5_5,frame_mk,plan_mk]
  let ins := node5M 3 (at1 j w) a b c c'
  have lt : c <ₚ ins := by
    have h := fieldM_lt_any (show ins ≠ Z from Equations.nz _) 4
    unfold ins at h; rwa [fieldM_node5_4] at h
  have rt : c' <ₚ ins := by
    have h := fieldM_lt_any (show ins ≠ Z from Equations.nz _) 5
    unfold ins at h; rwa [fieldM_node5_5] at h
  refine ⟨hit,⟨leTrans lt (leTrans (leStep ins) (lt_node3_3 201 _ _ ins)),ok⟩,
    ⟨leTrans rt (leTrans (leStep ins) (lt_node3_3 201 _ _ ins)),ok'⟩,?_⟩
  rw [← pc,← pc']

#print axioms split_ok
#print axioms offer_ok
#print axioms deny_ok
#print axioms affirm_ok
end Shell
end StockSponsor.PRA.Delayed
