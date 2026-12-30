import StockD4CodeBasic

/-! Ordered signed conjunction and negation expansion. This is a reusable
local layer over an arbitrary lower checker: the accepted children are actual
prior table rows of that checker at the sign-specific exact new frames. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4CodeSigned
open Bridge Code
open StockSponsor.PRA
open StockD4CodeHeader (frame plan instr childCheck child_eval okPR ok_eval readCheck read_eval and_eval eq_eval)
open StockD4CodeBasic (W f p i sel signed pushF slot reserve use fn)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockActualTable (rows result result_at)
variable {M : Type} [Ops M] [Model M]

def conjF (sign : Nat) (a b : PR 2) : PR 2 := signed sign (pNode2 11 a b)
def negF (sign : Nat) (a : PR 2) : PR 2 := signed sign (pNode1 10 a)
def twoPos (a b : PR 2) : PR 2 := pushPR (signed 17 a) (pushF 17 b)
def send : PR 2 := use (slot .zero) (slot (constN 1))
def take : PR 2 := use (slot (constN 1)) (slot .zero)
def give (x : PR 2) : PR 2 := pNode2 4 send x
def negateP : PR 2 := use (slot (constN 1)) (pNode2 4 take (give (slot .zero)))
def negateN : PR 2 := use (give (slot .zero)) (slot (constN 1))
def extend (j meth body : PR 2) : PR 2 :=
  reserve (pNode2 10 (pNode2 4 meth (slot j)) body)

def split : PR 2 :=
  pAnd (readCheck (sel 1) f (conjF 17 (sel 2) (sel 3)))
    (pAnd (childCheck (sel 4) (twoPos (sel 2) (sel 3)))
      (pEq p (reserve (use (slot (sel 1)) (fn (pNode1 12 (field (sel 4) 2)))))))
def offer : PR 2 :=
  pAnd (readCheck (sel 1) f (conjF 18 (sel 2) (sel 3)))
    (pAnd (childCheck (sel 4) (pushF 18 (sel 2)))
      (pAnd (childCheck (sel 5) (pushF 18 (sel 3)))
        (pEq p (reserve (use (give (pNode2 2 (fn (field (sel 4) 2)) (fn (field (sel 5) 2))))
          (slot (sel 1)))))))
def negate (ins outs : Nat) (method : PR 2) : PR 2 :=
  pAnd (readCheck (sel 1) f (negF ins (sel 2)))
    (pAnd (childCheck (sel 3) (pushF outs (sel 2))) (pEq p (extend (sel 1) method (field (sel 3) 2))))

def vals (step : PR 2) (w : M) := push w (push (rows step w) Fin.elim0)

theorem fields (step : PR 2) (w : M) :
    eval W (vals step w) = w ∧ eval f (vals step w) = frame w ∧
    eval p (vals step w) = plan w ∧ eval i (vals step w) = instr w := by
  simp only [f,p,i,W,fieldE,Equations.proj]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem sel_eval (step : PR 2) (w : M) (j : Nat) : eval (sel j) (vals step w) = fieldM (instr w) j := by
  rw [sel,fieldE,(fields step w).2.2.2]

def childGood (step : PR 2) (w F c : M) := c <ₚ w ∧ at2 (okPR step) c F = O

theorem child_val (step c F : PR 2) (w : M) :
    eval (childCheck c F) (vals step w) = O ↔ childGood step w (eval F (vals step w)) (eval c (vals step w)) := by
  unfold childGood
  rw [ok_eval]
  have a : eval (childCheck c F) (vals step w) = O ↔
      eval c (vals step w) <ₚ w ∧ frame (eval c (vals step w)) = eval F (vals step w) ∧
      result step (eval c (vals step w)) = O := child_eval step c F w
  exact a

theorem split_eval (step : PR 2) (w : M) :
    let j := fieldM (instr w) 1
    let a := fieldM (instr w) 2
    let b := fieldM (instr w) 3
    let c := fieldM (instr w) 4
    eval split (vals step w) = O ↔
      (j <ₚ at1 lenPR (frame w) ∧ valAtM j (frame w) = sPosM (eConjM a b)) ∧
      childGood step w (consN (sPosM a) (consN (sPosM b) (frame w))) c ∧
      plan w = splitAtM j (plan c) := by
  dsimp only
  rw [split,and_eval,and_eval,read_eval,child_val,eq_eval]
  simp only [conjF,signed,pNode1E,pNode2E,slot,fn,reserve,use,twoPos,pushF,StockSponsor.PRA.pushE,
    fieldE,sel_eval,(fields step w).2.1,(fields step w).2.2.1]
  rfl

theorem offer_eval (step : PR 2) (w : M) :
    let j := fieldM (instr w) 1
    let a := fieldM (instr w) 2
    let b := fieldM (instr w) 3
    let l := fieldM (instr w) 4
    let r := fieldM (instr w) 5
    eval offer (vals step w) = O ↔
      (j <ₚ at1 lenPR (frame w) ∧ valAtM j (frame w) = sNegM (eConjM a b)) ∧
      childGood step w (consN (sNegM a) (frame w)) l ∧
      childGood step w (consN (sNegM b) (frame w)) r ∧
      plan w = offerM j (plan l) (plan r) := by
  dsimp only
  rw [offer,and_eval,and_eval,and_eval,read_eval,child_val,child_val,eq_eval]
  simp only [conjF,signed,pNode1E,pNode2E,slot,fn,reserve,use,give,send,constN,StockWordFields.const_model,Equations.zero,pushF,StockSponsor.PRA.pushE,
    fieldE,sel_eval,(fields step w).2.1,(fields step w).2.2.1]
  rfl

theorem negate_eval (step : PR 2) (w : M) (a b : Nat) (meth : PR 2) :
    let j := fieldM (instr w) 1
    let t := fieldM (instr w) 2
    let c := fieldM (instr w) 3
    eval (negate a b meth) (vals step w) = O ↔
      (j <ₚ at1 lenPR (frame w) ∧ valAtM j (frame w) = node1M a (eNegM t)) ∧
      childGood step w (consN (node1M b t) (frame w)) c ∧
      plan w = extendM j (eval meth (vals step w)) (plan c) := by
  dsimp only
  rw [negate,and_eval,and_eval,read_eval,child_val,eq_eval]
  simp only [negF,signed,pNode1E,pNode2E,slot,reserve,extend,pushF,StockSponsor.PRA.pushE,
    fieldE,sel_eval,(fields step w).2.1,(fields step w).2.2.1]
  rfl

theorem methodP (step : PR 2) (w : M) : eval negateP (vals step w) = denyOutM := by
  unfold negateP give send take use slot constN
  simp only [pNode1E,pNode2E,StockWordFields.const_model,Equations.zero]
  rfl

theorem methodN (step : PR 2) (w : M) : eval negateN (vals step w) = affirmOutM := by
  unfold negateN give send use slot constN
  simp only [pNode1E,pNode2E,StockWordFields.const_model,Equations.zero]
  rfl

#print axioms split_eval
#print axioms offer_eval
#print axioms negate_eval
#print axioms methodP
#print axioms methodN
end Aperture.PRA.StockD4CodeSigned
