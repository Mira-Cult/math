import StockD4CodeHeader

/-! Exact d4cf local static checker for four instruction heads. Other
tags fail closed in this narrow module. The full checker can extend the
same step body; mutually recursive compiler output is not a premise. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4CodeBasic
open Bridge Code
open StockSponsor.PRA
open StockD4CodeHeader (frame plan instr codeTag mk mkPR packed yes nz nz_eval and_eval eq_eval readCheck read_eval childCheck child_eval okPR ok_eval)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRPaint (pushPR)
open StockActualTable (rows result result_at)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def W : PR 2 := .proj 0
def f : PR 2 := field W 1
def p : PR 2 := field W 2
def i : PR 2 := field W 3
def sel (j : Nat) : PR 2 := field i j
def signed (sg : Nat) (a : PR 2) : PR 2 := pNode1 sg a
def pushF (sg : Nat) (a : PR 2) : PR 2 := pushPR (signed sg a) f
def slot (a : PR 2) : PR 2 := pNode1 0 a
def reserve (a : PR 2) : PR 2 := pNode1 7 a
def use (a b : PR 2) : PR 2 := pNode2 9 a b
def fn (a : PR 2) : PR 2 := pNode1 3 a
def cutPrice (l r : PR 2) : PR 2 := reserve (pNode2 10 (fn l) r)
def botPrice (a : PR 2) : PR 2 := reserve (use (slot a) (pNode2 4 (pNode0 6) (pNode0 1)))
def linkPrice (a b : PR 2) : PR 2 := reserve (use (slot a) (slot b))

def cutCheck : PR 2 :=
  pAnd (childCheck (sel 2) (pushF 18 (sel 1)))
    (pAnd (childCheck (sel 3) (pushF 17 (sel 1)))
      (pEq p (cutPrice (field (sel 2) 2) (field (sel 3) 2))))
def botCheck : PR 2 :=
  pAnd (readCheck (sel 1) f (signed 17 (pNode0 7))) (pEq p (botPrice (sel 1)))
def linkCheck : PR 2 :=
  pAnd (readCheck (sel 1) f (signed 17 (sel 3)))
    (pAnd (readCheck (sel 2) f (signed 18 (sel 3))) (pEq p (linkPrice (sel 1) (sel 2))))
def reserveCheck : PR 2 :=
  pAnd (childCheck (sel 1) f) (pEq p (reserve (field (sel 1) 2)))

def body : PR 2 :=
  matchTag i 1 cutCheck
    (matchTag i 10 botCheck (matchTag i 11 linkCheck (matchTag i 14 reserveCheck .zero)))
def header : PR 2 := pAnd (pEq W (mkPR f p i)) (nz p)
def step : PR 2 := pAnd header body
def codeOk : PR 2 := okPR step

def vals (w : M) := push w (push (rows step w) Fin.elim0)
theorem fields (w : M) :
    eval W (vals w) = w ∧ eval f (vals w) = frame w ∧ eval p (vals w) = plan w ∧ eval i (vals w) = instr w := by
  simp only [f,p,i,W,fieldE,Equations.proj]
  exact ⟨rfl,rfl,rfl,rfl⟩
theorem sel_eval (w : M) (j : Nat) : eval (sel j) (vals w) = fieldM (instr w) j := by
  rw [sel,fieldE,(fields w).2.2.2]

def good (w : M) := result step w = O
def childGood (w F c : M) := c <ₚ w ∧ frame c = F ∧ good c

theorem child_val (c F : PR 2) (w : M) :
    eval (childCheck c F) (vals w) = O ↔ childGood w (eval F (vals w)) (eval c (vals w)) :=
  child_eval step c F w

theorem cut_eval (w : M) :
    let ins := instr w
    let a := fieldM ins 1
    let l := fieldM ins 2
    let r := fieldM ins 3
    eval cutCheck (vals w) = O ↔
      childGood w (consN (sNegM a) (frame w)) l ∧
      childGood w (consN (sPosM a) (frame w)) r ∧
      plan w = cutM (plan l) (plan r) := by
  dsimp only
  rw [cutCheck,and_eval,and_eval,child_val,child_val,eq_eval]
  simp only [pushF,signed,StockSponsor.PRA.pushE,pNode1E,sel_eval,(fields w).2.1,
    (fields w).2.2.1,cutPrice,reserve,fn,pNode2E,fieldE]
  rfl

theorem bot_eval (w : M) :
    let j := fieldM (instr w) 1
    eval botCheck (vals w) = O ↔
      (j <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR (frame w) ∧ valAtM j (frame w) = sPosM eBotM) ∧
      plan w = haltAtM j := by
  dsimp only
  rw [botCheck,and_eval,read_eval,eq_eval]
  simp only [signed,pNode1E,pNode0E,sel_eval,(fields w).2.1,(fields w).2.2.1,
    botPrice,reserve,use,slot,pNode2E]
  rfl

theorem link_eval (w : M) :
    let j := fieldM (instr w) 1
    let k := fieldM (instr w) 2
    let a := fieldM (instr w) 3
    eval linkCheck (vals w) = O ↔
      (j <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR (frame w) ∧ valAtM j (frame w) = sPosM a) ∧
      (k <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR (frame w) ∧ valAtM k (frame w) = sNegM a) ∧
      plan w = linkM j k := by
  dsimp only
  rw [linkCheck,and_eval,and_eval,read_eval,read_eval,eq_eval]
  simp only [signed,pNode1E,sel_eval,(fields w).2.1,(fields w).2.2.1,
    linkPrice,reserve,use,slot,pNode2E]
  rfl

theorem reserve_eval (w : M) :
    let c := fieldM (instr w) 1
    eval reserveCheck (vals w) = O ↔ childGood w (frame w) c ∧ plan w = planReserveM (plan c) := by
  dsimp only
  rw [reserveCheck,and_eval,child_val,eq_eval]
  simp only [sel_eval,(fields w).2.1,(fields w).2.2.1,reserve,pNode1E,fieldE]
  rfl

theorem local_eval (w : M) :
    good w ↔ (w = mk (frame w) (plan w) (instr w) ∧ plan w ≠ Z) ∧ eval body (vals w) = O := by
  unfold good
  rw [result_at]
  change eval step (vals w) = _ ↔ _
  rw [step,and_eval,header,and_eval,eq_eval,nz_eval]
  simp only [packed,(fields w).1,(fields w).2.1,(fields w).2.2.1,(fields w).2.2.2]

theorem code_plan_nz (w F : M) (h : at2 codeOk w F = O) :
    at1 StockD4CodeHeader.planPR w ≠ Z := by
  rw [StockD4CodeHeader.plan_eval]
  exact ((local_eval w).mp ((ok_eval step w F).mp h).2).1.2

theorem original_child (w F c : M) (h : childGood w F c) :
    at2 codeOk c F = O := (ok_eval step c F).mpr ⟨h.2.1,h.2.2⟩

theorem cut (w F : M) (h : at2 codeOk w F = O) (tag : fieldM (instr w) 0 = lit 1) :
    let a := fieldM (instr w) 1
    let l := fieldM (instr w) 2
    let r := fieldM (instr w) 3
    at2 codeOk l (consN (sNegM a) F) = O ∧
      at2 codeOk r (consN (sPosM a) F) = O ∧ plan w = cutM (plan l) (plan r) := by
  have top := (ok_eval step w F).mp h
  have bd := ((local_eval w).mp top.2).2
  unfold body at bd
  rw [pMatchIte,(fields w).2.2.2,ite_eq_left tag] at bd
  have info := (cut_eval w).mp bd
  dsimp only at info ⊢
  rw [← top.1]
  exact ⟨original_child _ _ _ info.1, original_child _ _ _ info.2.1,info.2.2⟩

theorem bot (w F : M) (h : at2 codeOk w F = O) (tag : fieldM (instr w) 0 = lit 10) :
    let j := fieldM (instr w) 1
    (j <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR F ∧ valAtM j F = sPosM eBotM) ∧ plan w = haltAtM j := by
  have top := (ok_eval step w F).mp h
  have bd := ((local_eval w).mp top.2).2
  unfold body at bd
  rw [pMatchIte,(fields w).2.2.2,ite_eq_right (by rw [tag]; exact lit_ne (by decide : 10 ≠ 1)),
    pMatchIte,(fields w).2.2.2,ite_eq_left tag] at bd
  rw [← top.1]
  exact (bot_eval w).mp bd

theorem link (w F : M) (h : at2 codeOk w F = O) (tag : fieldM (instr w) 0 = lit 11) :
    let j := fieldM (instr w) 1
    let k := fieldM (instr w) 2
    let a := fieldM (instr w) 3
    (j <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR F ∧ valAtM j F = sPosM a) ∧
    (k <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR F ∧ valAtM k F = sNegM a) ∧ plan w = linkM j k := by
  have top := (ok_eval step w F).mp h
  have bd := ((local_eval w).mp top.2).2
  unfold body at bd
  rw [pMatchIte,(fields w).2.2.2,ite_eq_right (by rw [tag]; exact lit_ne (by decide : 11 ≠ 1)),
    pMatchIte,(fields w).2.2.2,ite_eq_right (by rw [tag]; exact lit_ne (by decide : 11 ≠ 10)),
    pMatchIte,(fields w).2.2.2,ite_eq_left tag] at bd
  rw [← top.1]
  exact (link_eval w).mp bd

theorem reserve_sound (w F : M) (h : at2 codeOk w F = O) (tag : fieldM (instr w) 0 = lit 14) :
    let c := fieldM (instr w) 1
    at2 codeOk c F = O ∧ plan w = planReserveM (plan c) := by
  have top := (ok_eval step w F).mp h
  have bd := ((local_eval w).mp top.2).2
  unfold body at bd
  rw [pMatchIte,(fields w).2.2.2,ite_eq_right (by rw [tag]; exact lit_ne (by decide : 14 ≠ 1)),
    pMatchIte,(fields w).2.2.2,ite_eq_right (by rw [tag]; exact lit_ne (by decide : 14 ≠ 10)),
    pMatchIte,(fields w).2.2.2,ite_eq_right (by rw [tag]; exact lit_ne (by decide : 14 ≠ 11)),
    pMatchIte,(fields w).2.2.2,ite_eq_left tag] at bd
  have info := (reserve_eval w).mp bd
  rw [← top.1]
  exact ⟨original_child _ _ _ info.1,info.2⟩

#print axioms code_plan_nz
#print axioms cut
#print axioms bot
#print axioms link
#print axioms reserve_sound
end Aperture.PRA.StockD4CodeBasic
