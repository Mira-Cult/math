import StockD4CodeSigned

/-! Explicit d4 instruction checks for Fresh, AllT and both beta directions.
The actual proposed fresh/term admission PR predicates are parameters and
never equated with a semantic theorem or supplied complete CodeBackend. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4CodeQuant
open Bridge Code
open StockSponsor.PRA
open StockD4CodeHeader (frame plan instr and_eval eq_eval readCheck read_eval childCheck)
open StockD4CodeBasic (f p sel signed pushF slot reserve fn use)
open StockD4CodeSigned (vals fields sel_eval childGood child_val give send extend)
open StockIndexedUnifiedPRRawPlug (plugPR)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRRawRoles (lenPR)
variable {M : Type} [Ops M] [Model M]

def openBody (a t : PR 2) : PR 2 := two plugPR (pair a .zero) t
def allRoof (sign : Nat) (s a : PR 2) : PR 2 := signed sign (pNode2 12 s a)
def appRoof (sign : Nat) (s a t : PR 2) : PR 2 := signed sign (pNode2 9 (pNode2 6 s a) t)
def select : PR 2 := use (slot (constN 1)) (pNode2 4 send (slot .zero))

def family (fresh : PR 2) : PR 2 :=
  let j := sel 1; let s := sel 2; let a := sel 3; let n := sel 4; let c := sel 5
  pAnd (readCheck j f (allRoof 18 s a))
    (pAnd (two fresh (pair s n) (pair a f))
      (pAnd (childCheck c (pushF 18 (openBody a (pNode2 0 s n))))
        (pEq p (reserve (use (give (fn (field c 2))) (slot j))))))

def allT (term : PR 2) : PR 2 :=
  let j := sel 1; let s := sel 2; let a := sel 3; let t := sel 4; let c := sel 5
  pAnd (readCheck j f (allRoof 17 s a))
    (pAnd (two term s t)
      (pAnd (childCheck c (pushF 17 (openBody a t)))
        (pEq p (extend j select (field c 2)))))

def alias (sign : Nat) : PR 2 :=
  let j := sel 1; let s := sel 2; let a := sel 3; let t := sel 4; let c := sel 5
  pAnd (readCheck j f (appRoof sign s a t))
    (pAnd (childCheck c (pushF sign (openBody a t)))
      (pEq p (reserve (pNode2 10 (slot j) (field c 2)))))

theorem method (step : PR 2) (w : M) : eval select (vals step w) = selectBodyM := by
  unfold select send use slot constN
  simp only [pNode1E,pNode2E,StockWordFields.const_model,Equations.zero]
  rfl

theorem fam_eval (step fresh : PR 2) (w : M) :
    let j := fieldM (instr w) 1; let s := fieldM (instr w) 2; let a := fieldM (instr w) 3
    let n := fieldM (instr w) 4; let c := fieldM (instr w) 5
    eval (family fresh) (vals step w) = O ↔
    (j <ₚ at1 lenPR (frame w) ∧ valAtM j (frame w) = sNegM (eAllM s a)) ∧
    at2 fresh (pairN s n) (pairN a (frame w)) = O ∧
    childGood step w (consN (sNegM (at2 plugPR (pairN a Z) (ePM s n))) (frame w)) c ∧
    plan w = familyM j (plan c) := by
  dsimp only
  unfold family
  rw [and_eval,and_eval,and_eval,read_eval,child_val,eq_eval]
  simp only [allRoof,signed,pushF,pNode1E,pNode2E,StockSponsor.PRA.pushE,openBody,twoE,pairE,Equations.zero,
    reserve,use,give,send,fn,slot,constN,StockWordFields.const_model,sel_eval,fieldE,(fields step w).2.1,
    (fields step w).2.2.1]
  rfl

theorem allT_eval (step term : PR 2) (w : M) :
    let j := fieldM (instr w) 1; let s := fieldM (instr w) 2; let a := fieldM (instr w) 3
    let t := fieldM (instr w) 4; let c := fieldM (instr w) 5
    eval (allT term) (vals step w) = O ↔
    (j <ₚ at1 lenPR (frame w) ∧ valAtM j (frame w) = sPosM (eAllM s a)) ∧
    at2 term s t = O ∧ childGood step w (consN (sPosM (at2 plugPR (pairN a Z) t)) (frame w)) c ∧
    plan w = extendM j selectBodyM (plan c) := by
  dsimp only
  unfold allT
  rw [and_eval,and_eval,and_eval,read_eval,child_val,eq_eval]
  simp only [allRoof,signed,pushF,pNode1E,pNode2E,StockSponsor.PRA.pushE,openBody,twoE,pairE,Equations.zero,
    reserve,extend,slot,method,sel_eval,fieldE,(fields step w).2.1,(fields step w).2.2.1]
  rfl

theorem alias_eval (step : PR 2) (w : M) (sign : Nat) :
    let j := fieldM (instr w) 1; let s := fieldM (instr w) 2; let a := fieldM (instr w) 3
    let t := fieldM (instr w) 4; let c := fieldM (instr w) 5
    eval (alias sign) (vals step w) = O ↔
    (j <ₚ at1 lenPR (frame w) ∧ valAtM j (frame w) = node1M sign (eApM (eAbsM s a) t)) ∧
    childGood step w (consN (node1M sign (at2 plugPR (pairN a Z) t)) (frame w)) c ∧
    plan w = aliasAtM j (plan c) := by
  dsimp only
  unfold alias
  rw [and_eval,and_eval,read_eval,child_val,eq_eval]
  simp only [appRoof,signed,pushF,pNode1E,pNode2E,StockSponsor.PRA.pushE,openBody,twoE,pairE,Equations.zero,
    reserve,slot,sel_eval,fieldE,(fields step w).2.1,(fields step w).2.2.1]
  rfl

#print axioms fam_eval
#print axioms allT_eval
#print axioms alias_eval
end Aperture.PRA.StockD4CodeQuant
