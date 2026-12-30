import StockSponsorPRARecodeCanonical
import StockSponsorPRADelayedSeqParse
import StockSponsorPRADelayedPA
import OriginalSeedRecoder.Transport.ReviewLists

/-!
**Search terms** · source sequent recoding | ordered sequents | antecedents and succedents | native canonicalization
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

open StockWordFields (nth)
open StockModelCutInference (seqM)
open StockModelOrderedCat (size size_zero size_cons)
open Delayed.Template (field_nth)
open Checker

def side (w : M) := mapM formPR w
def seqPR : PR 1 :=
  pair (one (mapPR formPR) (field (.proj 0) 0)) (one (mapPR formPR) (field (.proj 0) 1))
def sq (q : M) := at1 seqPR q

theorem sideZ : side (Z:M) = Z := mapM_Z _
theorem sideCons (a l : M) : side (consN a l) = consN (fm a) (side l) := mapM_cons ..

theorem sides (q : M) : sq q = pairN (side (nth q 0)) (side (nth q 1)) := by
  unfold sq seqPR at1
  rw [pairE,oneE,oneE,fieldE,fieldE,Equations.proj,field_nth,field_nth]
  rfl

theorem seqAt (l r : M) : sq (seqM l r) = pairN (side l) (side r) := by
  rw [sides,(StockModelCutInference.fields ..).1,(StockModelCutInference.fields ..).2]

theorem tailSmall {l : M} (e : l ≠ Z) : Aperture.PRA.tail l <ₚ l := by
  have t := consGrows (Aperture.PRA.head l) (Aperture.PRA.tail l)
  rw [StockPairRaw.cons_eta l e] at t
  exact t

theorem countSide : ∀ l : M, count (side l) = size l := by
  apply Delayed.strongQF
  · unfold side mapM size count; pra_matrix
  intro l ih
  by_cases e : l = Z
  · rw [e,sideZ,countNil,size_zero]
  rw [← StockPairRaw.cons_eta l e,sideCons,countCons,size_cons]
  exact congrArg S (ih _ (tailSmall e))

theorem canonicalSide : ∀ l : M, Parsed .forms l → normL (side l) = side l := by
  apply Delayed.strongQF
  · unfold Parsed normL side mapM; pra_matrix
  intro l ih h
  by_cases e : l = Z
  · rw [e,sideZ,normNil]
  rw [← StockPairRaw.cons_eta l e] at h ⊢
  obtain ⟨hf,ht⟩ := StockModelSourceGrammar.forms_cons _ _ h
  rw [sideCons,normCons,canonicalForm _ hf,ih _ _ ht]
  exact tailSmall e

theorem canonicalSeq {q : M} (h : Parsed .sequent q) : normS (sq q) = sq q := by
  obtain ⟨hl,hr⟩ := StockModelSourceGrammar.sequent_lists _ h
  rw [sides,normS,fstPair,sndPair,canonicalSide _ hl,canonicalSide _ hr]

#print axioms seqAt
#print axioms countSide
#print axioms canonicalSeq
end StockSponsor.PRA.Recode
