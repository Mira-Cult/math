import StockNextRows
import StockPRAActualTable
import StockIndexedUnifiedPRRawDebt
import StockIndexedUnifiedPRQuiet
import StockIndexedUnifiedPRRawPlay
import StockSponsorPRAWalletBridge

/-! Actual numerical return of a symmetric Line, without a new author or debit.
The original saved recipient is retained byte-for-byte; the line is wrapped
by the actual historical sym constructor. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelReturnSym
open Bridge Code
open StockWordFields (field_model match_model push_model const_model nth)
open StockStackGo (lit_eq)
open StockStackScore (withOne node1_model)
open StockNextRows (n3 n3_fields)
open StockIndexedUnifiedPRPaintThin (node3 vector3 vector2)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRReturn (retWordPR)
open StockIndexedUnifiedPRQuiet (quietPR)
open StockIndexedUnifiedPRRawDebt (debtPR massPR massStep objStep profileStep)
open StockActualTable (result rows result_at prior_exact)
open StockSponsor.PRA (withdrawM withdrawM_Z)
variable {M : Type} [Ops M] [Model M]

def n5 (tag : Nat) (a b c d e : M) : M :=
  consN (lit tag) (consN a (consN b (consN c (consN d (consN e Z)))))

theorem n5_fields (tag : Nat) (a b c d e : M) :
    nth (n5 tag a b c d e) 0 = lit tag ∧
    nth (n5 tag a b c d e) 1 = a ∧ nth (n5 tag a b c d e) 2 = b ∧
    nth (n5 tag a b c d e) 3 = c ∧ nth (n5 tag a b c d e) 4 = d ∧
    nth (n5 tag a b c d e) 5 = e := by
  simp [n5,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem one_fields (tag : Nat) (j : M) :
    nth (withOne tag j) 0 = lit tag ∧ nth (withOne tag j) 1 = j := by
  simp [withOne,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem node3_model {k : Nat} (tag : Nat) (a b c : PR k) (v : Fin k → M) :
    eval (node3 tag a b c) v = n3 tag (eval a v) (eval b v) (eval c v) := by
  rw [node3,vector3,vector2,push_model,const_model,push_model,push_model,push_model,Equations.zero]
  rfl

theorem caseAt {k : Nat} (x : PR k) (actual tag : Nat) (yes no : PR k) (v : Fin k → M)
    (h : nth (eval x v) 0 = lit actual) :
    eval (StockIndexedUnifiedPRArithmetic.matchTag x tag yes no) v =
      if actual = tag then eval yes v else eval no v := by
  rw [match_model,h]
  by_cases q : actual = tag
  · rw [ite_eq_left (lit_eq.mpr q),ite_eq_left q]
  · rw [ite_eq_right (fun t => q (lit_eq.mp t)),ite_eq_right q]

def before (A D J : M) := n3 88 A D (withOne 76 J)
def after (A D J : M) := n3 88 A (withOne 44 D) J

theorem quiet_exact (A D J X Y : M) :
    at1 quietPR (n5 121 A D (withOne 76 J) X Y) = after A D J := by
  let w := n5 121 A D (withOne 76 J) X Y
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  have f := n5_fields 121 A D (withOne 76 J) X Y
  have j := one_fields 76 J
  have h0 : nth (eval (.proj 0) v) 0 = lit 121 := by rw [Equations.proj,v0,f.1]
  have h1 : nth (eval (field (.proj 0) 3) v) 0 = lit 76 := by
    rw [field_model,Equations.proj,v0,f.2.2.2.1,j.1]
  change eval quietPR v = _
  unfold quietPR
  simp (config := {decide := true}) only [caseAt _ _ _ _ _ _ h0, ite_false, ite_true]
  unfold retWordPR
  simp (config := {decide := true}) only [caseAt _ _ _ _ _ _ h1, ite_false, ite_true]
  rw [node3_model,StockIndexedUnifiedPRArithmetic.unary,push_model,const_model,push_model,Equations.zero]
  simp only [field_model,Equations.proj,v0]
  rw [show nth w 1 = A from f.2.1,show nth w 2 = D from f.2.2.1,
    show nth w 3 = withOne 76 J from f.2.2.2.1,j.2]
  rfl

def packetPR : PR 1 :=
  let f := field (PR.proj 0)
  StockIndexedUnifiedPRRawPlay.node5 121 (f 1) (f 2) (f 3) .zero .zero

def selectedPR : PR 1 := one quietPR packetPR

theorem packet_exact (A D J : M) :
    at1 packetPR (before A D J) = n5 121 A D (withOne 76 J) Z Z := by
  let v := push (before A D J) Fin.elim0
  have v0 : v 0 = before A D J := rfl
  have f := n3_fields 88 A D (withOne 76 J)
  change eval packetPR v = _
  unfold packetPR StockIndexedUnifiedPRRawPlay.node5 StockIndexedUnifiedPRRawLift.nodePR
  simp only [List.foldr_cons,List.foldr_nil,push_model,const_model,field_model,Equations.proj,v0,before,
    f.2.1,f.2.2.1,f.2.2.2,Equations.zero]
  rfl

theorem selected_exact (A D J : M) :
    at1 selectedPR (before A D J) = after A D J := by
  unfold at1 selectedPR
  rw [oneE]
  change at1 quietPR (at1 packetPR (before A D J)) = _
  rw [packet_exact,quiet_exact]

def mass (j : M) : M := F (at1 massPR j)

theorem mass_sym (j : M) : mass (withOne 76 j) = S (mass j) := by
  let w := withOne 76 j
  let v := push w (push (rows massStep w) Fin.elim0)
  have v0 : v 0 = w := rfl
  have v1 : v 1 = rows massStep w := rfl
  have f := one_fields 76 j
  have low : S j ≤ₚ w := by
    change S j ≤ₚ consN _ (consN j Z)
    exact leTrans (leSucc (leTrans (leParts j Z) (StockPairRaw.pair_large j Z)))
      (leTrans (leStep _) (consGrows _ _))
  have canon : eval (.proj 1) v = rows massStep (eval (.proj 0) v) := by
    rw [Equations.proj,Equations.proj,v0,v1]
  have prev : eval (StockIndexedUnifiedPRTable.priorPR (.proj 0) (field (.proj 0) 1) (.proj 1)) v =
      at1 massPR j := by
    have l : S (eval (field (.proj 0) 1) v) ≤ₚ eval (.proj 0) v := by
      rw [field_model,Equations.proj,v0,f.2]
      exact low
    rw [prior_exact massStep _ _ _ v canon l,field_model,Equations.proj,v0,f.2]
    rfl
  change F (result massStep w) = _
  rw [result_at]
  change F (eval massStep v) = _
  unfold massStep
  rw [pairE,fstPair]
  have h0 : nth (eval (.proj 0) v) 0 = lit 76 := by rw [Equations.proj,v0,f.1]
  unfold objStep
  simp (config := {decide := true}) only [caseAt _ _ _ _ _ _ h0, ite_false, ite_true]
  change eval (inc (one first
    (StockIndexedUnifiedPRTable.priorPR (.proj 0) (field (.proj 0) 1) (.proj 1)))) v = _
  rw [incE,oneE,prev]
  rfl

theorem ret_debt (A D J : M) : at1 debtPR (n3 88 A D J) = mass J := by
  let w := n3 88 A D J
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  have f := n3_fields 88 A D J
  change eval debtPR v = _
  have h0 : nth (eval (.proj 0) v) 0 = lit 88 := by rw [Equations.proj,v0,f.1]
  unfold debtPR
  simp (config := {decide := true}) only [caseAt _ _ _ _ _ _ h0, ite_false, ite_true]
  change eval (one first (one massPR (field (.proj 0) 3))) v = _
  rw [oneE,oneE,field_model,Equations.proj,v0,f.2.2.2]
  rfl

theorem exact_debt (A D J : M) :
    at1 debtPR (before A D J) = S (at1 debtPR (at1 selectedPR (before A D J))) := by
  rw [selected_exact,before,after,ret_debt,ret_debt,mass_sym]

theorem same_aperture (A D J : M) :
    nth (at1 selectedPR (before A D J)) 1 = A ∧
    nth (at1 selectedPR (before A D J)) 3 = nth (nth (before A D J) 3) 1 := by
  rw [selected_exact]
  exact ⟨(n3_fields 88 A (withOne 44 D) J).2.1,by
    rw [show nth (after A D J) 3 = J from (n3_fields 88 A (withOne 44 D) J).2.2.2,
      show nth (before A D J) 3 = withOne 76 J from (n3_fields 88 A D (withOne 76 J)).2.2.2,
      (one_fields 76 J).2]⟩

/-- The source-owned saved recipient remains the unique input to the
same predeclared numerical price reifier before and after the quiet row. -/
theorem exact_recipient_price (recipientPrice : PR 1) (A D J : M) :
    let old := at1 recipientPrice (nth (nth (before A D J) 3) 1)
    let new := at1 recipientPrice (nth (at1 selectedPR (before A D J)) 3)
    withdrawM Z old = S new := by
  dsimp only
  rw [withdrawM_Z,(same_aperture A D J).2]

theorem strict_debt (A D J : M) :
    at1 debtPR (at1 selectedPR (before A D J)) <ₚ at1 debtPR (before A D J) := by
  rw [exact_debt]
  exact leR _

#print axioms exact_recipient_price
#print axioms selected_exact
#print axioms exact_debt
#print axioms same_aperture
end Aperture.PRA.StockModelReturnSym

