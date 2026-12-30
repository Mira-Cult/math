import StockSponsorPRADelayedPathSet
/-!
**Search terms** · Extensionality | guard request | EqSubst | historical Relate | set equality | MOVE | ordered Link | hereditary substitution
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

namespace Upper
open Linked.ReadSet (pack L collect level lhs rhs frame equal fa gb matrix)
open Linked (open_relation)
open Closing (check_clash)

def duty (R : M → M → Prop) (s d w rev H T : M) :=
  Travel R s d (freshA w) (freshB w) (node2M 0 (freshA w) (freshB w)) rev H T
def leftTask (R : M → M → Prop) (s d C : M) :=
  let w := source s d C
  duty R s d w Z (L w) (trClashM (rhs w) (freshB w))
def rightTask (R : M → M → Prop) (s d C : M) :=
  let w := source s d C
  duty R s d w O (Linked.ReadSet.R w) (trClashM (lhs w) (freshA w))

def Transfer (R : M → M → Prop) (s d C w rev H T : M) :=
  Keeps C H →
  Route R s H (node2M 0 (freshA w) (freshB w)) (freshA w) (freshB w) →
  memM (sPosM (fromAtom (F (ends d)) (G (ends d)) (freshA w) (freshB w) rev)) H = O →
  Done (call s d w rev H) ∧ Delivers H (toAtom (F (ends d)) (G (ends d))
    (freshA w) (freshB w) rev) (answer (call s d w rev H)) T

theorem byMoves (g : M) (h : Rules P R) (s d C : M)
    (hx : Stable (F (ends d))) (hy : Stable (G (ends d)))
    (l : let w := source s d C
         Transfer R s d C w Z (L w) (trClashM (rhs w) (freshB w)))
    (r : let w := source s d C
         Transfer R s d C w O (Linked.ReadSet.R w) (trClashM (lhs w) (freshA w))) :
    memM (sNegM (eqAt (S s) (F (ends d)) (G (ends d)))) C = O →
    Done (flagged (S s) d g C) ∧ treeCheckM (answer (flagged (S s) d g C)) C = O := by
  intro neg
  let x := F (ends d)
  let y := G (ends d)
  let w := source s d C
  have hs : Linked.ReadSet.level w = s := fstPair ..
  have hX : lhs w = x := by simp only [lhs,w,source,pack,sndPair,fstPair,x]
  have hY : rhs w = y := by simp only [rhs,w,source,pack,sndPair,fstPair,y]
  have hC : frame w = C := by simp only [frame,w,source,pack,sndPair]
  have ha : Stable (freshA w) := ⟨safe_p ..,lift_p ..⟩
  have hb : Stable (freshB w) := ⟨safe_p ..,lift_p ..⟩
  have he : equal w = eqAt s (freshA w) (freshB w) := by rw [equal,hs]; rfl
  have hf : fa w = eApM x (freshA w) := by rw [fa,hX]; rfl
  have hg : gb w = eApM y (freshB w) := by rw [gb,hY]; rfl
  have kl : Keeps C (L w) := by
    iterate 11 apply Keeps.push
    rw [hC]; exact keeps_self _
  have kr : Keeps C (Linked.ReadSet.R w) := by
    iterate 11 apply Keeps.push
    rw [hC]; exact keeps_self _
  obtain ⟨dl,cl⟩ := l kl (h.read ha hb (by
    rw [← he]; iterate 6 apply memM_cons_tail
    exact inside ..)) (by
      change memM (sPosM (fromAtom x y (freshA w) (freshB w) Z)) (L w) = O
      rw [fromAtom,ite_eq_left rfl,← hf]; exact memM_cons_tail (inside ..))
  obtain ⟨dr,cr⟩ := r kr (h.read ha hb (by
    rw [← he]; iterate 6 apply memM_cons_tail
    exact inside ..)) (by
      change memM (sPosM (fromAtom x y (freshA w) (freshB w) O)) (Linked.ReadSet.R w) = O
      rw [fromAtom,ite_eq_right oneNeZero,← hg]; exact memM_cons_tail (inside ..))
  obtain ⟨done,e⟩ := scheduleFlag g s d C dl dr
  refine ⟨done,?_⟩
  rw [e]
  change treeCheckM (collect w _ _) C = O
  conv => lhs; arg 2; rw [← hC]
  apply ExtSetShelterShell.exact
  · rw [Linked.ReadSet.matrix,hC,hs,hX,hY]
    rw [eq_succ] at neg
    exact neg
  · rw [plug_all]; rfl
  · change plugM (freshB w) Z (plugM (freshA w) O (Linked.ReadSet.matrix w)) = _
    rw [Linked.ReadSet.matrix,hs,hX,hY,open_relation _ _ _ _ _ hx hy ha hb,he,hf,hg]
    rfl
  · apply cl.2.2
    apply check_clash
    · rw [hY]; simpa only [toAtom,ite_true] using cl.2.1
    exact cl.1.mem (inside ..)
  · apply cr.2.2
    apply check_clash
    · rw [hX]; simpa only [toAtom,oneNeZero,ite_false] using cr.2.1
    exact cr.1.mem (inside ..)

theorem successorFlag (g : M) (h : Rules P R) (s d C : M)
    (l : leftTask R s d C) (r : rightTask R s d C) :
    R (pairN (S s) C) d →
    memM (sNegM (eqAt (S s) (F (ends d)) (G (ends d)))) C = O →
    Done (flagged (S s) d g C) ∧ treeCheckM (answer (flagged (S s) d g C)) C = O := by
  intro u
  obtain ⟨_,hx,hy,_⟩ := (h.openAt ..).mp u
  exact byMoves g h s d C hx hy (fun kl => l (h.weaken kl _ _ u)) (fun kr => r (h.weaken kr _ _ u))

theorem successor (h : Rules P R) (s d C : M)
    (l : leftTask R s d C) (r : rightTask R s d C) : Solve R (S s) d C := by
  exact successorFlag Z h s d C l r

#print axioms byMoves
#print axioms successorFlag
#print axioms successor
end Upper
end StockSponsor.PRA.Delayed.Paths
