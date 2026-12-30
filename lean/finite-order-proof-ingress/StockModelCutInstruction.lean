import StockModelReturnSym
import StockIndexedUnifiedPRInstruction

/-! Actual numerical retained Cut instruction in any PRA model.
Selected header 141 carries the two already-issued child codes.
This row makes one closure and advances to the true right child. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutInstruction
open Bridge Code
open StockWordFields (field_model push_model const_model)
open StockStackScore (withOne withTwo)
open StockNextRows (n3 n3_fields withTwo_fields)
open StockModelReturnSym (caseAt node3_model)
open StockIndexedUnifiedPRPaintThin (node2 vector2)
open StockIndexedUnifiedPRArithmetic (field quad)
open StockIndexedUnifiedPRInstruction (runInstrPR runInstrWith newCap)
variable {M : Type} [Ops M] [Model M]

def cutClos (A l L G : M) : M :=
  consN (lit 59) (consN A (consN l (consN L (consN G Z))))

def execCut (C G A l r L R : M) : M :=
  n3 85 C R (withTwo 57 (consN (withTwo 19 r (withOne 17 A)) (StockWordFields.nth G 1))
    (consN (cutClos A l L G) (StockWordFields.nth G 2)))

theorem pair_node_model {k : Nat} (tag : Nat) (a b : PR k) (v : Fin k → M) :
    eval (node2 tag a b) v = withTwo tag (eval a v) (eval b v) := by
  rw [node2,vector2,push_model,const_model,push_model,push_model,Equations.zero]
  rfl

theorem raw_cut (C G I : M) (tag : StockWordFields.nth I 0 = lit 141) :
    at3 runInstrPR C G I =
      execCut C G (StockWordFields.nth I 1) (StockWordFields.nth I 2) (StockWordFields.nth I 3)
        (StockWordFields.nth I 4) (StockWordFields.nth I 5) := by
  let v := push C (push G (push I Fin.elim0))
  have c : v 0 = C := rfl
  have g : v 1 = G := rfl
  have i : v 2 = I := rfl
  have t : StockWordFields.nth (eval (.proj 2) v) 0 = lit 141 := by
    rw [Equations.proj,i,tag]
  change eval runInstrPR v = _
  unfold runInstrPR runInstrWith
  simp (config := {decide := true}) only [caseAt _ _ _ _ _ _ t,ite_true,ite_false]
  simp only [node3_model,newCap,pair_node_model,StockIndexedUnifiedPRArithmetic.unary,
    quad,push_model,const_model,field_model,Equations.zero,Equations.proj,c,g,i]
  rfl

theorem preserved (C F g A l r L R : M) :
    let d := execCut C (withTwo 57 F g) A l r L R
    let cap := StockWordFields.nth d 3
    StockWordFields.nth d 1 = C ∧ StockWordFields.nth d 2 = R ∧
    StockWordFields.nth cap 1 = consN (withTwo 19 r (withOne 17 A)) F ∧
    StockWordFields.nth cap 2 = consN (cutClos A l L (withTwo 57 F g)) g ∧
    StockWordFields.nth (cutClos A l L (withTwo 57 F g)) 3 = L ∧
    StockWordFields.nth (cutClos A l L (withTwo 57 F g)) 4 = withTwo 57 F g := by
  simp [execCut,n3,withTwo,withOne,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons,cutClos]

#print axioms raw_cut
#print axioms preserved
end Aperture.PRA.StockModelCutInstruction

