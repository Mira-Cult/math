import StockSponsorPRADelayedPathRoute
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

open Covariance (Directed orient orient_rec front origin turn directed_qf)

theorem unroll (p : Directed C t x y d) :
    d = node2M 0 x y ∧ memM (sPosM (eqAt t x y)) C = O ∨
    d = node1M 5 (fieldM d 1) ∧ Directed C t y x (fieldM d 1) := by
  unfold Directed at p
  rw [orient_rec] at p
  split at p
  · rename_i e
    simp only [front,origin,predS,fstPair,sndPair] at p
    have a := congrArg F p.2.1
    have b := congrArg G p.2.1
    simp only [fstPair,sndPair] at a b
    subst x y
    exact .inl ⟨e,p.2.2⟩
  split at p
  · rename_i e
    unfold turn at p
    by_cases u : orient (fieldM d 1) = Z
    · rw [u,condZ] at p; exact False.elim (p.1 rfl)
    rw [condNZ u] at p
    have m := p.2.2
    have k := p.2.1
    rw [front,predS,fstPair] at k
    rw [origin,predS,sndPair] at m
    have a := congrArg F k
    have b := congrArg G k
    simp only [fstPair,sndPair] at a b
    exact .inr ⟨e,u,by rw [← b,← a,StockPairRaw.pair_eta],m⟩
  exact False.elim (p.1 rfl)

theorem of_direction (h : Rules P R) (hx : Stable x) (hy : Stable y)
    (p : Directed C t x y d) : Route R t C d x y := by
  let one := fun x y d => Directed C t x y d → Route R t C d x y
  have test (a b : M) : QF (one a b) := by
    exact .imp (directed_qf (.par _) (.par _) (.par _) (.par _) .arg)
      (.conj (h.qf.atRoof _) (.eq end_term (.par _)))
  have step (a b w : M) (l : Stable a) (r : Stable b)
      (prev : w ≠ Z → one b a (fieldM w 1)) : one a b w := by
    intro y
    rcases unroll y with ⟨rfl,m⟩|⟨e,q⟩
    · exact h.read l r m
    have nz : w ≠ Z := fun z => node1M_ne_zero _ _ (e.symm.trans z)
    exact e.symm ▸ (prev nz q).flip h
  have all : ∀ w, one x y w ∧ one y x w := by
    apply strongQF
    · exact .conj (test ..) (test ..)
    intro w ih
    exact ⟨step x y w hx hy (fun nz => (ih _ (fieldM_lt_any nz 1)).2),
      step y x w hy hx (fun nz => (ih _ (fieldM_lt_any nz 1)).1)⟩
  exact (all d).1 p

#print axioms of_direction
end StockSponsor.PRA.Delayed.Paths
