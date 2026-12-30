import StockSponsorPRADelayedTreeBuilders
import StockSponsorPRADelayedBinaryQF

/-!
**Search terms** · identity proof checker | two recursive calls | signed environment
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

namespace Closing
open Static (Rep Branch dispatch readTag)
open Static.Identity (Data eqCase apCase negCase andCase allCase trivialCase)
open Aperture.Code (left right)
set_option maxHeartbeats 700000
open RichGentzen (E Tree Br Line)
open Static (Task Clause)
variable {X : Type} {u : X → Nat}

set_option linter.unusedSimpArgs false
open Static.Identity (atom)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)

def Correct (a L D : M) := Form a → Named L →
  memM (sPosM (shut L Z a)) D = O → memM (sNegM (shut L Z a)) D = O →
  treeCheckM (proof a L D) D = O

def firstFrame (a L D : M) :=
  let x := shut L Z (fieldM a 1)
  let y := shut L Z (fieldM a 2)
  cond (fieldM a 0 ⊖ₚ lit 10) (consN (sPosM x) (consN (sNegM x) D))
    (consN (sNegM x) (consN (sPosM x) (consN (sPosM y) D)))

def secondArgs (a L D : M) :=
  let x := shut L Z (fieldM a 1)
  let y := shut L Z (fieldM a 2)
  let v := ePM (fieldM a 1) (brRoofM D)
  let z := shut (consN v L) Z (fieldM a 2)
  cond (fieldM a 0 ⊖ₚ lit 11)
    (pairN L (consN (sNegM y) (consN (sPosM x) (consN (sPosM y) D))))
    (pairN (consN v L) (consN (sPosM z) (consN (sNegM z) D)))

theorem induction (step : ∀ a L D : M, a ≠ Z →
    Correct (fieldM a 1) L (firstFrame a L D) →
    Correct (fieldM a 2) (F (secondArgs a L D)) (G (secondArgs a L D)) →
    Correct a L D) (a L D : M) : Correct a L D := by
  let good := fun u : M => Correct (F u) (F (G u)) (G (G u))
  let l := fun u : M => pairN (fieldM (F u) 1) (pairN (F (G u))
    (firstFrame (F u) (F (G u)) (G (G u))))
  let r := fun u : M => pairN (fieldM (F u) 2) (secondArgs (F u) (F (G u)) (G (G u)))
  have all : ∀ u, good u := by
    refine binaryQF good F l r ?_ ?_ ?_ ?_ ?_
    · unfold good Correct Form shape Named foldrM memM treeCheckM proof shut F G
      unfold sPosM sNegM node1M consN pairN tri
      pra_matrix
    · unfold F; pra_matrix
    · unfold l firstFrame sNegM sPosM node1M shut F G fieldM consN pairN tri
      pra_matrix
    · unfold r secondArgs sNegM sPosM node1M shut ePM brRoofM node2M F G fieldM consN pairN tri
      pra_matrix
    intro u hl hr
    obtain ⟨a,L,D,rfl⟩ : ∃ a L D, u = pairN a (pairN L D) :=
      ⟨_,_,_,by rw [StockPairRaw.pair_eta,StockPairRaw.pair_eta]⟩
    unfold l good at hl
    unfold r good at hr
    unfold good
    simp only [fstPair,sndPair] at hl hr ⊢
    by_cases nz : a = Z
    · intro form
      rw [Form,nz,shape_zero] at form
      exact False.elim (zeroNeOne form)
    exact step _ _ _ nz (hl (fieldM_lt_any nz _)) (hr (fieldM_lt_any nz _))
  have h := all (pairN a (pairN L D))
  unfold good at h
  rwa [fstPair,sndPair,fstPair,sndPair] at h

#print axioms induction
end Closing
end StockSponsor.PRA.Delayed
