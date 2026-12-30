import StockSponsorPRARecodeTypedForm
import StockSponsorPRADelayedInstTerm
import OriginalSeedRecoder.Transport.ReviewChange

/-!
**Search terms** · numeral transformations | recoding commutes with lift substitution and accumulated shift
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

open StockIndexedSourcePRNumTransform (shiftNPR substNPR substNVar)
open StockIndexedSourcePRLift (numLiftPR numLiftVar)
open StockStackGo (lit_eq)
open StockLegacyInitGate (equalEval)
open Delayed.Numeric (walk_step src_one)
open Checker
attribute [local instance] Classical.propDecidable

theorem condMap (f : M → M) (i a b : M) :
    f (cond i a b) = cond i (f a) (f b) := by
  by_cases e : i = Z
  · rw [e,condZ,condZ]
  rw [condNZ e,condNZ e]

theorem varLift (i k : M) :
    num (at2 numLiftVar i k) = nLift k (pairN Z i) := by
  have e : at2 numLiftVar i k = node1M 0 (cond (k ⊖ₚ i) (S i) i) := by
    unfold at2 numLiftVar
    rw [src_one,chooseE,Aperture.PRA.subE,incE,Equations.proj,Equations.proj]
    rfl
  rw [e,num_var,liftVar,Exec.less,condMap (pairN Z)]

theorem varSub (i k w : M) :
    num (at2 substNVar i (pairN k w)) = nSub k (num w) (pairN Z i) := by
  have e : at2 substNVar i (pairN k w) =
      if i = k then w else cond (i ⊖ₚ k) (node1M 0 i) (node1M 0 (Aperture.PRA.P i)) := by
    let v := push i (push (pairN k w) Fin.elim0)
    have v0 : v 0 = i := rfl
    have v1 : v 1 = pairN k w := rfl
    change eval substNVar v = _
    unfold substNVar
    simp only [equalEval,oneE,chooseE,src_one,Aperture.PRA.subE,predE,Equations.proj,
      v0,v1,fE,gE,fstPair,sndPair]
  rw [e,subVar]
  split
  · rename_i h; rw [Exec.eqvHit _ _ h]
  · rename_i h; rw [Exec.eqvMiss _ _ h,Exec.less,condMap num,num_var,num_var]

def shiftVar : PR 2 := StockIndexedSourcePRNumTransform.src1 0 (Aperture.Code.add (.proj 0) (.proj 1))

theorem varShift (i k : M) : at2 shiftVar i k = node1M 0 (i ⊕ₚ k) := by
  unfold at2 shiftVar
  rw [src_one,addE,Equations.proj,Equations.proj]; rfl

def walkNum (op : PR 2) (c a : M) := num (at2 (StockIndexedSourcePRNumTransform.numPR op) a c)

macro "num_walk" : tactic => `(tactic|
  (unfold walkNum
   rw [walk_step] <;> try exact Equations.nz _
   simp (config := {decide := true}) only [fieldM_node0_0,fieldM_node1_0,fieldM_node2_0,
     fieldM_node1_1,fieldM_node2_1,fieldM_node2_2,lit_eq,ite_true,ite_false]))

theorem walkVar (op : PR 2) (c i : M) :
    walkNum op c (node1M 0 i) = num (at2 op i c) := by num_walk

theorem walkZero (op : PR 2) (c : M) :
    walkNum op c (node0M 1) = pairN O Z := by num_walk; rw [num_zero]

theorem walkSucc (op : PR 2) (c a : M) :
    walkNum op c (node1M 2 a) = pairN (lit 2) (walkNum op c a) := by num_walk; rw [num_succ]

theorem walkAdd (op : PR 2) (c a b : M) :
    walkNum op c (node2M 3 a b) = pairN (lit 3) (pairN (walkNum op c a) (walkNum op c b)) := by
  num_walk; rw [num_add]

theorem walkMul (op : PR 2) (c a b : M) :
    walkNum op c (node2M 4 a b) = pairN (lit 4) (pairN (walkNum op c a) (walkNum op c b)) := by
  num_walk; rw [num_mul]

theorem liftNum (k : M) : ∀ a : M, Parsed .numeral a →
    num (at2 numLiftPR a k) = nLift k (num a) := by
  change ∀ a, Parsed .numeral a → walkNum numLiftVar k a = nLift k (num a)
  apply numInd
  · unfold walkNum num nLift numM; pra_matrix
  · intro i; rw [walkVar,num_var,varLift]
  · rw [walkZero,num_zero,liftZero]
  · intro a _ h; rw [walkSucc,num_succ,liftSucc,h]
  · intro a b _ _ h g; rw [walkAdd,num_add,liftOp (Exec.ltLit (by decide)),h,g]
  · intro a b _ _ h g; rw [walkMul,num_mul,liftOp (Exec.ltLit (by decide)),h,g]

theorem subNum (k w : M) : ∀ a : M, Parsed .numeral a →
    num (at2 substNPR a (pairN k w)) = nSub k (num w) (num a) := by
  change ∀ a, Parsed .numeral a → walkNum substNVar (pairN k w) a = nSub k (num w) (num a)
  apply numInd
  · unfold walkNum num nSub numM; pra_matrix
  · intro i; rw [walkVar,num_var,varSub]
  · rw [walkZero,num_zero,subZeroN]
  · intro a _ h; rw [walkSucc,num_succ,subSucc,h]
  · intro a b _ _ h g; rw [walkAdd,num_add,subOp (Exec.ltLit (by decide)),h,g]
  · intro a b _ _ h g; rw [walkMul,num_mul,subOp (Exec.ltLit (by decide)),h,g]

theorem shiftNumZ : ∀ a : M, Parsed .numeral a → num (at2 shiftNPR a Z) = num a := by
  change ∀ a : M, Parsed .numeral a → walkNum shiftVar Z a = num a
  apply numInd
  · unfold walkNum num; pra_matrix
  · intro i; rw [walkVar,varShift,addZ]
  · rw [walkZero,num_zero]
  · intro a _ h; rw [walkSucc,num_succ,h]
  · intro a b _ _ h g; rw [walkAdd,num_add,h,g]
  · intro a b _ _ h g; rw [walkMul,num_mul,h,g]

theorem shiftNumS (k : M) : ∀ a : M, Parsed .numeral a →
    num (at2 shiftNPR a (S k)) = nLift Z (num (at2 shiftNPR a k)) := by
  change ∀ a, Parsed .numeral a → walkNum shiftVar (S k) a = nLift Z (walkNum shiftVar k a)
  apply numInd
  · unfold walkNum num nLift numM; pra_matrix
  · intro i
    rw [walkVar,walkVar,varShift,varShift,num_var,num_var,liftVar,Exec.large (leZ _),addS]
  · rw [walkZero,walkZero,liftZero]
  · intro a _ h; rw [walkSucc,walkSucc,liftSucc,h]
  · intro a b _ _ h g; rw [walkAdd,walkAdd,liftOp (Exec.ltLit (by decide)),h,g]
  · intro a b _ _ h g; rw [walkMul,walkMul,liftOp (Exec.ltLit (by decide)),h,g]

#print axioms liftNum
#print axioms subNum
#print axioms shiftNumZ
#print axioms shiftNumS
end StockSponsor.PRA.Recode
