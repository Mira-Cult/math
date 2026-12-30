import StockSponsorPRADelayedPathRank
import StockSponsorPRADelayedExtDiagonalLink
/-!
**Search terms** · EqSubst | historical Relate | descriptor height | move and ask bounds
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Paths
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable


open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedSourcePRScope (srcField)
open StockIndexedUnifiedPRRawRoles (big)
open Aperture.Code (inc)

open Aperture.Code (one two left right constant add chooseZero)
open StockIndexedUnifiedPRBadTest (times)
open Static (period tick)
open RelateCodeModel (rawAsk rawMove)
open ExtDiagonalLink (linkM descriptor)
open ReadDispatch (historical)

def pathRank : PR 1 :=
  let w := PR.proj 0
  let d := left (right w)
  let s := left (right (right w))
  let a := right (right (right w))
  let h := fun x => two (appendAt heightRow) x .zero
  let scale := fun x => inc (one (period 3) x)
  let triple := fun x => two times (constant 3) (h x)
  chooseZero (left w)
    (two times (scale d) (inc (triple (left a))))
    (two times (scale s) (inc (inc (add (two times (constant 7) (h d))
      (triple (left (right (right (right a)))))))))

theorem path_ask (s l a : M) : at1 pathRank (rawAsk s l a) = askRank s (F a) := by
  let g := push (rawAsk s l a) Fin.elim0
  have e : g 0 = rawAsk s l a := rfl
  change eval pathRank g = _
  simp only [pathRank,chooseE,leftE,rightE,Equations.proj,e,rawAsk,fstPair,sndPair,
    condZ,twoE,oneE,incE,constant_eval,Equations.zero]
  rfl

theorem path_move (d s l v : M) :
    at1 pathRank (rawMove d s l v) = moveRank s d (descriptor v) := by
  let g := push (rawMove d s l v) Fin.elim0
  have e : g 0 = rawMove d s l v := rfl
  change eval pathRank g = _
  simp only [pathRank,chooseE,leftE,rightE,Equations.proj,e,rawMove,fstPair,sndPair,
    condO,twoE,oneE,incE,constant_eval,Equations.zero,addE]
  rfl

def Done (w : M) := Terminates historical.entry historical.turn historical.bound pathRank w
def answer (w : M) := closeVal historical.entry historical.turn historical.bound pathRank w

theorem finish (w z : M) (h : BranchAllM historical w
    (fun q => at1 pathRank q <ₚ at1 pathRank w ∧ Done q)
    (fun q r => r = answer q) (fun r => r = z)) :
    Done w ∧ answer w = z := by
  obtain ⟨_,rfl,tree⟩ := h.toLocalM answer (fun _ _ => rfl)
  exact clause_unfold_M (Nat.le_refl _) (tree.weaken
    (fun q _ ⟨⟨lt,term⟩,e⟩ => ⟨lt,term,e.symm⟩) (Nat.le_refl _))

#print axioms path_ask
#print axioms path_move
#print axioms finish
end StockSponsor.PRA.Delayed.Paths
