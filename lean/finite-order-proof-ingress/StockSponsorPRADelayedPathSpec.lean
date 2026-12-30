import StockSponsorPRADelayedMatrixRoute
/-!
**Search terms** · EqSubst | historical Relate | uniform QF tests | recursive predicate with changing context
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

open Linked (Delivers)

def ask (s d C : M) := rawAsk s Z (pairN d (pairN Z C))
def move (s d a b q rev C : M) := rawMove d s Z (ExtDiagonalLink.linkM a b q rev C)
noncomputable def fromAtom (x y a b rev : M) :=
  if rev = Z then eApM x a else eApM y b
noncomputable def toAtom (x y a b rev : M) :=
  if rev = Z then eApM y b else eApM x a

def Solve (R : M → M → Prop) (s d C : M) :=
  R (pairN s C) d →
  memM (sNegM (eqAt s (F (ends d)) (G (ends d)))) C = O →
  Done (ask s d C) ∧ treeCheckM (answer (ask s d C)) C = O

def Travel (R : M → M → Prop) (s d a b q rev C T : M) :=
  R (pairN (S s) C) d → Route R s C q a b →
  memM (sPosM (fromAtom (F (ends d)) (G (ends d)) a b rev)) C = O →
  Done (move s d a b q rev C) ∧ Delivers C (toAtom (F (ends d)) (G (ends d)) a b rev)
    (answer (move s d a b q rev C)) T

structure Checked (R : M → M → Prop) : Prop where
  solve : ∀ s d C, Solve R s d C
  travel : ∀ s d a b q rev C T, Travel R s d a b q rev C T

theorem Checked.eq (k : Checked R) (p : Route R t C d x y)
    (m : memM (sNegM (eqAt t x y)) C = O) : Done (ask t d C) ∧ treeCheckM (answer (ask t d C)) C = O :=
  k.solve _ _ _ p.1 (by rw [p.2,fstPair,sndPair]; exact m)

theorem Checked.mem (k : Checked R) {a b : M} (p : Route R (S t) C d x y) (q : Route R t C e a b)
    (m : memM (sPosM (eApM x a)) C = O) (n : memM (sNegM (eApM y b)) C = O) :
    Done (move t d a b e Z C) ∧ treeCheckM
      (Linked.complete (answer (move t d a b e Z C)) (trClashM y b)) C = O := by
  obtain ⟨done,h⟩ := k.travel t d a b e Z C (trClashM y b) p.1 q
    (by rw [p.2,fstPair,sndPair,fromAtom,ite_eq_left rfl]; exact m)
  rw [p.2,fstPair,sndPair,toAtom,ite_eq_left rfl] at h
  exact ⟨done,h.2.2 (Closing.check_clash h.2.1 (h.1.mem n))⟩

#print axioms Checked.mem
end StockSponsor.PRA.Delayed.Paths
