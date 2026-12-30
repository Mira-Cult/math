import StockSponsorPRADelayedInstNum
/-!
**Search terms** · induction | comprehension | raw formula substitution | lift through a binder | parser preservation
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
namespace StockSponsor.PRA.Delayed.Inst
open Aperture.PRA
open Aperture.Bridge (PR)
open Numeric
open IndIngress
open StockSponsorSourceWordCheck (clauses)
open StockModelSourceGrammar (Parsed syntax_node syntax_case syntax_nonzero pickModel Slots SlotType)
open StockModelOrderedCat (size size_cons size_zero)
open StockIndexedSourcePRNumTransform (numPR shiftTmPR substNPR substNVar shiftNPR)
open StockIndexedSourcePRLift (numLiftPR numLiftVar tmLiftPR fullLiftPR)
open StockIndexedSourcePRSubst (fullSubPR)
open StockD4NominalSourceLegal (nominalScope)
open StockStackGo (lit_eq)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

open StockLegacyInitGate (equalEval)
variable {a w : M}

theorem shift (p : Parsed .term w) (k : M) : Parsed .term (at2 shiftTmPR w k) := by
  rw [shift_tm]
  split
  · rename_i e
    apply parsedIndNumericTerm
    refine num _ _ ?_ _ (digit p e)
    intro i
    unfold at2
    rw [src_one]; exact var _
  exact set ..

theorem lift (p : Parsed .term a) (s k : M) : Parsed .term (at3 tmLiftPR a s k) := by
  rw [lift_tm]
  split
  · rename_i e
    by_cases z : s = Z
    · rw [z,condZ]
      apply parsedIndNumericTerm
      refine num _ _ ?_ _ (digit p e)
      intro i
      unfold at2 numLiftVar
      rw [src_one]; exact var _
    rw [condNZ z]; exact p
  split
  · by_cases z : k ⊖ₚ fieldM a 2 = Z
    · rw [z,condZ]; exact set ..
    rw [condNZ z]; exact p
  exact p

theorem replace (p : Parsed .term a) (q : Parsed .term w) (s k : M) :
    Parsed .term (subTm a s k w) := by
  rw [sub_tm]
  split
  · rename_i e
    by_cases z : s = Z
    · rw [z,condZ]
      split
      · rename_i f
        apply parsedIndNumericTerm
        refine num _ _ ?_ _ (digit p e)
        intro i
        let v := push i (push (pairN k (fieldM w 1)) Fin.elim0)
        have h0 : v 0 = i := rfl
        have h1 : v 1 = pairN k (fieldM w 1) := rfl
        change Parsed .numeral (eval substNVar v)
        unfold substNVar
        simp only [equalEval,oneE,chooseE,src_one,subE,predE,Equations.proj,h0,h1,fE,gE,fstPair,sndPair]
        split
        · exact digit q f
        by_cases r : i ⊖ₚ k = Z
        · rw [r,condZ]; exact var _
        rw [condNZ r]; exact var _
      exact p
    rw [condNZ z]; exact p
  split
  · split
    · exact q
    by_cases z : fieldM a 2 ⊖ₚ k = Z
    · rw [z,condZ]; exact p
    rw [condNZ z]; exact set ..
  exact p

#print axioms shift
#print axioms lift
#print axioms replace
end StockSponsor.PRA.Delayed.Inst
