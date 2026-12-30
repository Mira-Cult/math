import StockSponsorPRADelayedPathWire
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

open Static (Calc Rep closeBound)
open Static.Relate (Job Link Need clauses D weight ht_le)
open RelateCodeModel (calc_mul calc_scale solve_eval)
variable {X : Type} {u : X → Nat} {l : X → Bool} {s : X → Z3Source.SortTy}
variable {v : X → Link} {a : X → Need} {d : X → D}

theorem padded {w b : M} (ok : Done w) (le : at1 pathRank w ≤ₚ b) :
    G (run (tick clauses.entry clauses.turn)
      (at1 (period clauses.bound) (S b)) (launchM clauses.entry w Z)) = answer w := by
  rw [ReadDispatch.entry_eq,ReadDispatch.turn_eq,ReadDispatch.bound_eq,
    close_le_padding _ _ _ _ _ _ le ok,stateM,sndPair]
  rfl

theorem solve (p : Rep u s) (legacy : Rep u l) (q : Rep u a) (x : M)
    (ok : Done (rawAsk (at1 p.out.pr x) (at1 legacy.out.pr x) (at1 q.out.pr x))) :
    at1 (legacy.Relate_solve p q).out.pr x =
      answer (rawAsk (at1 p.out.pr x) (at1 legacy.out.pr x) (at1 q.out.pr x)) := by
  rw [solve_eval]
  exact padded ok (by rw [path_ask]; exact budget_ask ..)

theorem travel (p : Rep u s) (legacy : Rep u l) (f : Rep u d) (q : Rep u v) (x : M)
    (ok : Done (rawMove (at1 f.out.pr x) (at1 p.out.pr x) (at1 legacy.out.pr x) (at1 q.out.pr x))) :
    at1 (legacy.Relate_travel p f q).out.pr x =
      answer (rawMove (at1 f.out.pr x) (at1 p.out.pr x) (at1 legacy.out.pr x) (at1 q.out.pr x)) := by
  let j := fun y => Job.move (d y) (s y) (l y) (v y)
  let seed : Calc u (fun y => Static.code (j y)) :=
    (Static.K 1).zip (f.pair (p.pair (legacy.pair q))).out
  let bound := p.scale.mul ((((Static.K 7).mul f.out).plus
    ((Static.K 3).mul q.Link_q.out)).plus (Static.K 2))
  have fit (y : X) : weight (j y) ≤ Static.Relate.scale (s y) *
      (7 * Static.code (d y) + 3 * Static.code ((v y).q) + 2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left 7 (Static.Relate.ht_le (d y))) (Nat.mul_le_mul_left 3 (Static.Relate.ht_le (v y).q))) 2)
  let c' : Static.Clause (fun z : Job => Static.code z)
      (Static.Below (fun z : Job => Static.code z) weight Static.Relate.result)
      Static.Relate.result := clauses
  change at1 (closeBound c' j seed bound fit).pr x = _
  rw [closeBound_eval]
  have e : at1 seed.pr x =
      rawMove (at1 f.out.pr x) (at1 p.out.pr x) (at1 legacy.out.pr x) (at1 q.out.pr x) := by
    simp only [seed,Calc_zip_M,Rep_pair_M,Calc_K_M,lit_one,rawMove] <;> rfl
  rw [e]
  apply padded ok
  rw [path_move]
  simp only [bound,calc_mul,Calc_plus_M,Calc_K_M,calc_scale,ExtDiagonalLink.q]
  exact budget_move ..

#print axioms solve
#print axioms travel
end StockSponsor.PRA.Delayed.Paths
