import StockSponsorPRARecodeLiftFormula

/-!
**Search terms** · eigenrule side conditions | sequent wf test | ordered lift | native clear and move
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

open StockIndexedSourcePRSeqWell (step allPR seqWfPR)
open StockIndexedSourcePRWell (wfPR)
open StockIndexedSourcePRLift (liftVectorPR seqLiftPR)
open StockIndexedUnifiedPRTableAt (tableAt)
open StockWordFields (nth field_model)
open Delayed.Numeric (lift_vec_cons seq_lift)
open Checker
attribute [local instance] Classical.propDecidable

theorem allCons (x l c : M) :
    at2 allPR (consN x l) c = if at2 wfPR x c = O then at2 allPR l c else Z := by
  rw [allPR,appendAt_eq]
  let t := at2 (tableAt step) (consN x l) c
  let v := push (consN x l) (push t (push c Fin.elim0))
  have v0 : v 0 = consN x l := rfl
  have v1 : v 1 = t := rfl
  have v2 : v 2 = c := rfl
  change eval step v = _
  unfold step
  simp only [chooseE,StockLegacyInitGate.equalEval,twoE,incE,oneE,priorE,Equations.proj,
    Equations.zero,v0,v1,v2,predE,fE,gE]
  have e : Aperture.PRA.P (consN x l) = pairN x l := predS _
  rw [e,fstPair,sndPair,condNZ (show consN x l ≠ Z from Equations.nz _)]
  unfold t
  rw [priorM_tableAtM _ _ (show l <ₚ consN x l from consGrows _ _)]
  rfl

theorem clearSide (c : M) : ∀ l : M, Parsed .forms l →
    at2 allPR l c ≠ Z → clear (env c) (side l) ≠ Z := by
  apply Delayed.strongQF
  · unfold Parsed clear side mapM; pra_matrix
  intro l ih h ok
  by_cases e : l = Z
  · rw [e,sideZ,clearNil]; exact oneNeZero
  have small := tailSmall e
  rw [← StockPairRaw.cons_eta l e] at h ok ⊢
  obtain ⟨hf,ht⟩ := StockModelSourceGrammar.forms_cons _ _ h
  rw [allCons] at ok
  split at ok
  · rename_i checked
    rw [sideCons,clearCons]
    exact ⟨typedForm _ _ hf checked,ih _ small ht ok⟩
  exact False.elim (ok rfl)

theorem moveSide (s : M) : ∀ l : M, Parsed .forms l →
    side (at2 liftVectorPR l s) = move s (side l) := by
  apply Delayed.strongQF
  · unfold Parsed move side mapM; pra_matrix
  intro l ih h
  by_cases e : l = Z
  · rw [e,liftVectorPR,mapVec_Z,sideZ,moveNil]
  have small := tailSmall e
  rw [← StockPairRaw.cons_eta l e] at h ⊢
  obtain ⟨hf,ht⟩ := StockModelSourceGrammar.forms_cons _ _ h
  rw [lift_vec_cons,sideCons,sideCons,moveCons,liftFormula _ hf,ih _ small ht]

theorem clearSeq {q c : M} (h : Parsed .sequent q) (ok : at2 seqWfPR q c = O) :
    clear (env c) (F (sq q)) ≠ Z ∧ clear (env c) (G (sq q)) ≠ Z := by
  obtain ⟨l,r⟩ := StockModelSourceGrammar.sequent_lists _ h
  have v : Aperture.PRA.cond (at2 allPR (nth q 0) c) Z (at2 allPR (nth q 1) c) = O := by
    unfold at2 seqWfPR at ok
    rw [chooseE,twoE,twoE,Equations.zero,field_model,field_model,Equations.proj,Equations.proj] at ok
    exact ok
  rw [sides,fstPair,sndPair]
  by_cases z : at2 allPR (nth q 0) c = Z
  · rw [z,condZ] at v; exact False.elim (oneNeZero v.symm)
  rw [condNZ z] at v
  exact ⟨clearSide _ _ l z,clearSide _ _ r (fun e => oneNeZero (v.symm.trans e))⟩

theorem moveSeq {q : M} (h : Parsed .sequent q) (s : M) :
    side (nth (at2 seqLiftPR q s) 0) = move s (F (sq q)) ∧
    side (nth (at2 seqLiftPR q s) 1) = move s (G (sq q)) := by
  obtain ⟨l,r⟩ := StockModelSourceGrammar.sequent_lists _ h
  rw [(seq_lift q s).1,(seq_lift q s).2,sides,fstPair,sndPair]
  exact ⟨moveSide _ _ l,moveSide _ _ r⟩

#print axioms allCons
#print axioms clearSeq
#print axioms moveSeq
end StockSponsor.PRA.Recode
