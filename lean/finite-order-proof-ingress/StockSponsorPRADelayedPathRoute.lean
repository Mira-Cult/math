import StockSponsorPRADelayedPathRules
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

theorem ends_term (x : M) : ends (node1M 2 x) = pairN (fieldM x 1) (fieldM x 1) := by
  apply drec_finish _ ends_total
  unfold menu caseList
  refine dispatch_hit_all_M (i:=2) ?_ rfl (pure_all_M ?_)
  · rw [tagAt,fstPair,node1M,headCons]
  erw [Rep_pair_M,Rep.Term_value,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,
    fstPair,fieldM_node1_1]

theorem Route.stable (h : Rules P R) (p : Route R t C d x y) : Stable x ∧ Stable y := by
  obtain ⟨_,l,r,_⟩ := (h.openAt ..).mp p.1
  rw [p.2,fstPair] at l
  rw [p.2,sndPair] at r
  exact ⟨l,r⟩

theorem Route.weaken (h : Rules P R) (p : Route R t C d x y) (k : Keeps C H) :
    Route R t H d x y := ⟨h.weaken k t d p.1,p.2⟩

theorem Rules.read (h : Rules P R) (hx : Stable x) (hy : Stable y)
    (m : memM (sPosM (eqAt t x y)) C = O) : Route R t C (node2M 0 x y) x y := by
  have v : ends (node2M 0 x y) = pairN x y := Numeric.ends_read ..
  refine ⟨(h.openAt ..).mpr ⟨node2M_ne_zero _ _ _,?_,?_,.inl ?_⟩,v⟩
  · rwa [v,fstPair]
  · rwa [v,sndPair]
  rw [fieldM_node2_1,fieldM_node2_2]
  exact ⟨rfl,m⟩

theorem Rules.term (h : Rules P R) (hx : Stable x) (w : P C d) (e : fieldM d 1 = x) :
    Route R Z C (node1M 2 d) x x := by
  have v := ends_term d
  rw [e] at v
  refine ⟨(h.openAt ..).mpr ⟨node1M_ne_zero _ _,?_,?_,.inr (.inl ?_)⟩,v⟩
  · rwa [v,fstPair]
  · rwa [v,sndPair]
  rw [fieldM_node1_1]
  exact ⟨rfl,rfl,w⟩

theorem Route.flip (h : Rules P R) (p : Route R t C d x y) :
    Route R t C (node1M 5 d) y x := by
  have v := ends_flip d
  rw [p.2,sndPair,fstPair] at v
  refine ⟨(h.openAt ..).mpr ⟨node1M_ne_zero _ _,?_,?_,.inr (.inr (.inl ?_))⟩,v⟩
  · rw [v,fstPair]; exact (p.stable h).2
  · rw [v,sndPair]; exact (p.stable h).1
  rw [fieldM_node1_1]
  exact ⟨rfl,p.1⟩

theorem Route.chain (h : Rules P R) (p : Route R t C d x y) (q : Route R t C e y z) :
    Route R t C (node2M 6 d e) x z := by
  have v := ends_chain d e
  rw [p.2,q.2,fstPair,sndPair] at v
  refine ⟨(h.openAt ..).mpr ⟨node2M_ne_zero _ _ _,?_,?_,.inr (.inr (.inr ?_))⟩,v⟩
  · rw [v,fstPair]; exact (p.stable h).1
  · rw [v,sndPair]; exact (q.stable h).2
  rw [fieldM_node2_1,fieldM_node2_2,p.2,q.2,sndPair,fstPair]
  exact ⟨rfl,p.1,q.1,rfl⟩

#print axioms Rules.term
#print axioms Route.chain
#print axioms Route.flip
end StockSponsor.PRA.Delayed.Paths
