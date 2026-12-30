import StockSponsorPRADelayedPathTable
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

def edge (P : M → M → Prop) (w d : M) (l r _ _ : Prop) :=
  let x := fieldM d 1
  let y := fieldM d 2
  let s := F w
  let C := G w
  Stable (F (ends d)) ∧ Stable (G (ends d)) ∧
  ((d = node2M 0 x y ∧ memM (sPosM (eqAt s x y)) C = O) ∨
    (d = node1M 2 x ∧ s = Z ∧ P C x) ∨
    (d = node1M 5 x ∧ l) ∨
    (d = node2M 6 x y ∧ l ∧ r ∧ G (ends x) = F (ends y)))

structure Rules (P R : M → M → Prop) : Prop where
  digits : Digits P
  qf : Test₂ R
  rows : ∀ w d, R w d ↔ d ≠ Z ∧ edge P w d (R w (fieldM d 1)) (R w (fieldM d 2))
    (R w (fieldM d 3)) (R w (fieldM d 4))

omit [Model M] in
theorem stable_qf : QF (Stable (M:=M)) := by
  unfold Stable Numeric.Safe wfEM closedEM liftSlot; pra_matrix

omit [Model M] in
theorem end_term : Term (ends (M:=M)) := by
  unfold ends pairN tri; pra_matrix

theorem paths (h : Digits P) : ∃ R, Rules P R := by
  suffices a : ∃ R : M → M → Prop, Test₂ R ∧ ∀ w d, R w d ↔ d ≠ Z ∧
      edge P w d (R w (fieldM d 1)) (R w (fieldM d 2)) (R w (fieldM d 3)) (R w (fieldM d 4)) by
    obtain ⟨R,r,u⟩ := a
    exact ⟨R,h,r,u⟩
  apply table (edge P)
  dsimp only [edge]
  refine QF.conj (by unfold F; pra_matrix) (.conj (qfAt stable_qf ?_)
    (.conj (qfAt stable_qf ?_) (.disj (.conj ?_ ?_) (.disj
      (.conj ?_ (.conj (by unfold F G; pra_matrix) (h.qf.use ?_ ?_))) ?_))))
  · unfold ends F pairN tri; pra_matrix
  · unfold ends F G pairN tri; pra_matrix
  · unfold node2M consN pairN tri fieldM F; pra_matrix
  · unfold memM sPosM node1M consN eqAt pairN tri fieldM F G; pra_matrix
  · unfold node1M consN pairN tri fieldM F; pra_matrix
  · unfold G; pra_matrix
  · unfold fieldM F; pra_matrix
  unfold ends flag valAtM run node1M node2M consN pairN tri fieldM F G
  pra_matrix

def Route (R : M → M → Prop) (t C d x y : M) :=
  R (pairN t C) d ∧ ends d = pairN x y

theorem Rules.openAt (h : Rules P R) (t C d : M) :
    R (pairN t C) d ↔ d ≠ Z ∧ Stable (F (ends d)) ∧ Stable (G (ends d)) ∧
    ((d = node2M 0 (fieldM d 1) (fieldM d 2) ∧ memM (sPosM (eqAt t (fieldM d 1) (fieldM d 2))) C = O) ∨
     (d = node1M 2 (fieldM d 1) ∧ t = Z ∧ P C (fieldM d 1)) ∨
     (d = node1M 5 (fieldM d 1) ∧ R (pairN t C) (fieldM d 1)) ∨
     (d = node2M 6 (fieldM d 1) (fieldM d 2) ∧ R (pairN t C) (fieldM d 1) ∧
        R (pairN t C) (fieldM d 2) ∧ G (ends (fieldM d 1)) = F (ends (fieldM d 2)))) := by
  rw [h.rows]
  simp only [edge,fstPair,sndPair]

theorem Rules.weaken (h : Rules P R) (k : Keeps C H) (t : M) :
    ∀ d, R (pairN t C) d → R (pairN t H) d := by
  apply strongQF
  · exact .imp (h.qf.atRoof _) (h.qf.atRoof _)
  intro d ih w
  obtain ⟨nz,a,b,c⟩ := (h.openAt ..).mp w
  refine (h.openAt ..).mpr ⟨nz,a,b,?_⟩
  rcases c with ⟨e,m⟩|⟨e,u,p⟩|⟨e,l⟩|⟨e,l,r,m⟩
  · exact .inl ⟨e,k.mem m⟩
  · exact .inr (.inl ⟨e,u,h.digits.weaken k _ p⟩)
  · exact .inr (.inr (.inl ⟨e,ih _ (fieldM_lt_any nz 1) l⟩))
  exact .inr (.inr (.inr ⟨e,ih _ (fieldM_lt_any nz 1) l,ih _ (fieldM_lt_any nz 2) r,m⟩))

#print axioms paths
#print axioms Rules.weaken
end StockSponsor.PRA.Delayed.Paths
