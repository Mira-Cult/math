import StockSponsorPRADelayedPathChain
/-!
**Search terms** · EqSubst | historical Relate | set equality | MOVE | ordered Link | hereditary substitution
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

open Static (Calc Rep closeBound)
open Static.Relate (Job Link Need clauses D weight ht_le)
open RelateCodeModel (calc_mul calc_scale solve_eval)
variable {X : Type} {u : X → Nat} {l : X → Bool} {s : X → Z3Source.SortTy}
variable {v : X → Link} {a : X → Need} {d : X → D}


open Linked (flag Terms termRow Keeps pairTerm)
open Aperture.Code (pair first second)

variable {P R : M → M → Prop}
variable {C H d e x y z t : M}

open Static (endRules exposureRules)
open Static.Relate (Exposure)
open DRecWire (menu caseList tagAt)

open Linked (readRoof openPartM readAsk_eval readPart_eval job_left job_right complete Delivers
  keeps_self keeps_push joinPieces join_eval stitch)
open Closing (inside)
open ExtDiagonalMoves (selected read_tag flipWord bothWord)
variable {a b q rev T : M}

def rest (s d a b q rev C T : M) := complete (answer (move s d a b q rev C)) T

theorem Route.there (h : Rules P R) (u : Route R t C q a b) : Route R t C (both q) b b :=
  (u.flip h).chain h u

theorem forward (h : Rules P R) (dir : rev = Z)
    (u : R (pairN (S t) C) d) (v : R (pairN (S t) C) e) (mid : G (ends d) = F (ends e))
    (l : Travel R t d a b q rev C (rest t e b b (both q) rev (onward t d a b q rev C) T))
    (r : Travel R t e b b (both q) rev (onward t d a b q rev C) T) :
    Travel R t (node2M 6 d e) a b q rev C T := by
  intro _ link arg
  rw [ends_chain,fstPair,sndPair,fromAtom,ite_eq_left dir] at arg
  obtain ⟨fin,p⟩ := l u link (by rw [fromAtom,ite_eq_left dir]; exact arg)
  have next := p.2.1
  rw [toAtom,ite_eq_left dir,mid] at next
  obtain ⟨done,k⟩ := r (h.weaken p.1 _ _ v) ((link.there h).weaken h p.1)
    (by rw [fromAtom,ite_eq_left dir]; exact next)
  obtain ⟨all,a⟩ := chain_forth _ _ _ _ _ _ _ _ dir fin done
  rw [a,ends_chain,fstPair,sndPair,toAtom,ite_eq_left dir]
  rw [toAtom,ite_eq_left dir] at k
  exact ⟨all,stitch p k⟩

theorem backward (h : Rules P R) (dir : rev ≠ Z)
    (u : R (pairN (S t) C) d) (v : R (pairN (S t) C) e) (mid : G (ends d) = F (ends e))
    (r : Travel R t e b b (both q) rev C (rest t d a b q rev (onward t e b b (both q) rev C) T))
    (l : Travel R t d a b q rev (onward t e b b (both q) rev C) T) :
    Travel R t (node2M 6 d e) a b q rev C T := by
  intro _ link arg
  rw [ends_chain,fstPair,sndPair,fromAtom,ite_eq_right dir] at arg
  obtain ⟨fin,p⟩ := r v (link.there h) (by rw [fromAtom,ite_eq_right dir]; exact arg)
  have next := p.2.1
  rw [toAtom,ite_eq_right dir,← mid] at next
  obtain ⟨done,k⟩ := l (h.weaken p.1 _ _ u) (link.weaken h p.1)
    (by rw [fromAtom,ite_eq_right dir]; exact next)
  obtain ⟨all,a⟩ := chain_back _ _ _ _ _ _ _ _ dir fin done
  rw [a,ends_chain,fstPair,sndPair,toAtom,ite_eq_right dir]
  rw [toAtom,ite_eq_right dir] at k
  exact ⟨all,stitch p k⟩

#print axioms forward
#print axioms backward
end StockSponsor.PRA.Delayed.Paths
