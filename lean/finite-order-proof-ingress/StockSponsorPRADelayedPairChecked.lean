import StockSponsorPRADelayedPairTree

/-!
**Search terms** · natural reflexivity | actual make3 | signed source frame | admitted numeral
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.PRA
open StockIndexedUnifiedPRScaffold (lookupPR dropPR tailPR)
open StockModelOrderedCat (size len_map)
open StockModelEmptyGuardRoster (binary_m)
open StockWordFields (nth)
open StockIndexedSourcePRScope (natPR)
open Static (Rep)
open RichGentzen (E Br Line)
open Z3Source (Ctx SortTy NumTm Tm)
open StockNatMatrixCov (NumPlan NatPair)
open Numeric (readName describePR)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {c : X → Ctx}
variable {t : X → NumTm} {h : X → Tm} {a : X → E} {s : X → SortTy} {C : X → Br}
variable {plan : X → NumPlan} {np : X → NatPair}

open Static.Occurrence (target inferAt)
open StockD4SourceRoofFactor (neg_cons)
open StockD4NominalSourceLegal (nominalScope)
open Closing (inside)
open StockModelCutInference (seqM)
open StockD4OldRootSigned (rootG)

theorem admitted_tree {P : M → Prop} {D t H : M} (hp : QF P) (h : Terms D P)
    (v : P t) (k : Keeps D H) (mem : memM (sNegM (Numeric.isNat (fieldM t 1))) H = O) :
    treeCheckM (tree t H) H = O := by
  apply tree_ok _ _ mem (ShiftMode.stable (h.safe v))
  let n := brRoofM H
  let w := ePM O n
  let A := context w (fieldM t 1) H
  obtain ⟨Q,hq,g⟩ := gauges w hp
  have u : Setup D n P Q := ⟨h,g,hp,hq⟩
  have root := root_context H n (fieldM t 1)
  apply accept
  · iterate 4 apply memM_cons_tail
    exact inside ..
  exact u.run t A _ v ⟨k.trans root.1,root.2⟩

theorem pair_checked {P : M → Prop} {D t r d H : M} (hp : QF P) (h : Terms D P)
    (l : P t) (v : P r) (k : Keeps D H)
    (mem : memM (sNegM (Numeric.natEq (fieldM t 1) (fieldM r 1))) H = O)
    (line : lineCheckM d H = O) (ends : lineEndsM d = pairN (fieldM t 1) (fieldM r 1)) :
    treeCheckM (pairTree H t r d) H = O := by
  unfold pairTree
  dsimp only
  apply Closing.check_offer mem
  · exact admitted_tree hp h l (k.push _) (inside ..)
  apply Closing.check_offer (inside ..)
  · exact admitted_tree hp h v ((k.push _).push _) (inside ..)
  apply Closing.check_equal (lineCheckM_cons_C (lineCheckM_cons_C line))
  rw [ends,fstPair,sndPair]
  exact inside ..

theorem admitted_source {P : M → Prop} {p c b X Y : M}
    (eq : at1 inferAt.out.pr (pairN p (pairN c b)) = seqM X Y)
    (nom : at1 nominalScope b = O)
    (hp : QF P) (h : Terms (at1 target.out.pr (pairN p (pairN c b))) P)
    (fit : Z <ₚ size c) (t : M) (depth : at1 natPR t ≤ₚ valAtM Z c) :
    P (at2 descriptor t b) := by
  refine h.described hp b _ nom ?_ t depth
  intro i lt
  obtain ⟨bound,read⟩ := Roster.guard_hit p c b Z i ⟨fit,lt⟩
  obtain ⟨j,e⟩ := (surface p c b Z Z _ _ eq).2.2.1 _ bound
  have hit := Anchored.original_membership j
  rw [e,read,Numeric.guard,condZ] at hit
  exact hit

theorem refl_member (p c b t : M)
    (eq : at1 inferAt.out.pr (pairN p (pairN c b)) =
      seqM Z (consN (node3M 1 Z (node1M 0 t) (node1M 0 t)) Z)) :
    let y := fieldM (at2 descriptor t b) 1
    memM (sNegM (Numeric.natEq y y)) (at1 target.out.pr (pairN p (pairN c b))) = O := by
  have N := (surface p c b Z Z _ _ eq).2.2.2.2
  rw [neg_cons] at N
  obtain ⟨fit,e⟩ := N.here
  have m := Anchored.original_membership fit
  rw [e] at m
  intro y
  unfold y
  rw [read_value,← show Numeric.term (node1M 0 t) b = Numeric.numeral b t by
    rw [Numeric.term_numeric _ _ (fieldM_node1_0 ..),fieldM_node1_1],← Numeric.render_eq]
  exact m

#print axioms pair_checked
#print axioms admitted_source
#print axioms refl_member
end StockSponsor.PRA.Delayed.Linked
