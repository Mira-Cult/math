import StockSponsorPRADelayedInst

/-!
**Search terms** · family | fresh eigenparameter | instruction 4 | literal reserve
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


namespace Shell
open StockIndexedUnifiedPRRawPlug (plugPR)

variable {w l r D a b : M} {j : PR 1} {s : Shell}

def famPrice (j : PR 1) (s : Shell) : PR 1 :=
  pNode1 7 (pNode2 9 (pNode2 4
    (pNode2 9 (pNode1 0 (constant 0)) (pNode1 0 (constant 1)))
    (pNode1 3 s.bill)) (pNode1 0 j))

def famProgram (j : PR 1) (s : Shell) : PR 4 :=
  let i := one j (.proj 0)
  let q := PR.proj 3
  let e : PR 4 := field (valuePR i q) 1
  let sort := field e 1
  let a := field e 2
  let u := one brRoofPR q
  let sub := pushPR (pNode1 18 (two plugPR (pair a .zero) (pNode2 0 sort u))) q
  mkPR q (one (famPrice j s) (.proj 0)) (pNode5 4 i sort a u
    (emit (.proj 0) (.proj 1) (.proj 2) s sub))

def fam (j : PR 1) (s : Shell) : Shell :=
  .custom (famPrice j s) (famProgram j s)

theorem fam_ok {u : M}
    (hit : at1 j w <ₚ at1 lenPR D ∧ valAtM (at1 j w) D = sNegM (eAllM u a))
    (child : Good s w l r (consN (sNegM (plugM (ePM u (brRoofM D)) Z a)) D)) :
    Good (fam j s) w l r D := by
  apply custom_ok
  let g := push w (push l (push r (push D Fin.elim0)))
  have g0 : g 0 = w := rfl
  have g1 : g 1 = l := rfl
  have g2 : g 2 = r := rfl
  have g3 : g 3 = D := rfl
  let e : PR 4 := field (valuePR (one j (.proj 0)) (.proj 3)) 1
  have key : eval e g = eAllM u a := by
    unfold e
    rw [fieldE,StockRawAppend.value_model,oneE,Equations.proj,Equations.proj,g0,g3]
    change fieldM (valAtM (at1 j w) D) 1 = _
    rw [hit.2,sNegM,fieldM_node1_1]
  have ea : eval (field e 1) g = u := by rw [fieldE,key,eAllM,fieldM_node2_1]
  have eb : eval (field e 2) g = a := by rw [fieldE,key,eAllM,fieldM_node2_2]
  let sub := pushPR (pNode1 18 (two plugPR (pair (field e 2) .zero) (pNode2 0 (field e 1) (one brRoofPR (.proj 3))))) (.proj 3)
  obtain ⟨ok,price⟩ := child (.proj 0) (.proj 1) (.proj 2) sub g (Equations.proj _ _)
    (Equations.proj _ _) (Equations.proj _ _) (by
      unfold sub; rw [pushE,pNode1E,twoE,pairE,eb,Equations.zero,pNode2E,ea,oneE,Equations.proj,g3]
      rfl)
  have cost : at1 (famPrice j s) w = familyM (at1 j w) (at1 s.bill w) := by
    unfold at1 famPrice
    simp only [pNode1E,pNode2E,constE,lit_zero,lit_one]
    rfl
  let c := eval (emit (.proj 0) (.proj 1) (.proj 2) s sub) g
  change at2 baseOk (eval (famProgram j s) g) D = O ∧ plan _ = _
  unfold famProgram
  rw [packed,pNode5E,ea,eb,oneE,oneE,oneE,Equations.proj,Equations.proj,g0,g3,plan_mk,cost]
  refine ⟨base_intro (planReserveM_nz _) ?_,rfl⟩
  rw [chosen,instr_mk,fieldM_node5_0]
  simp [table,StockD4CodeMux.branches,StockD4CodeMux.select,lit_eq_iff]
  apply (StockD4CodeQuant.fam_eval _ _ _).mpr
  rw [instr_mk,fieldM_node5_1,fieldM_node5_2,fieldM_node5_3,fieldM_node5_4,fieldM_node5_5,frame_mk,plan_mk]
  let ins := node5M 4 (at1 j w) u a (brRoofM D) c
  have lt : c <ₚ ins := by
    have h := fieldM_lt_any (show ins ≠ Z from Equations.nz _) 5
    unfold ins at h; rwa [fieldM_node5_5] at h
  refine ⟨hit,?_,⟨leTrans lt (leTrans (leStep ins) (lt_node3_3 201 _ _ ins)),ok⟩,?_⟩
  · apply (freshOkM_iff u (brRoofM D) a D).mpr
    have m := Anchored.original_membership hit.1
    rw [hit.2] at m
    have le := brRoofM_mem m
    rw [sNegM,fieldM_node1_1,roofM_rec] at le
    simp [eAllM,fieldM_node2_0,fieldM_node2_2,lit_eq_iff] at le
    exact ⟨le,leR _⟩
  rw [← price]

#print axioms fam_ok
end Shell
end StockSponsor.PRA.Delayed
