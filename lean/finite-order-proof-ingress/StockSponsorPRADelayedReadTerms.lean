import StockSponsorPRADelayedReadStep
import StockSponsorPRADelayedExtSetShelterShell

/-!
**Search terms** · binary induction | quantifier-free call graph | actual recursive child arguments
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

open Static.Provider (make0 make1 make2 make3 make4)
open StockModelSourceSetRefl (rule varCode)
open RelateCodeModel.ReadRank (askJob)
open Static (tick period)
open Static.Relate (clauses)
open Numeric (eqAt)

open Numeric

open Static.Relate (Link)
open RichGentzen (Tree)
variable {b y w : X → E} {rev : X → Bool} {p : X → Tree} {v : X → Link}

open RelateCodeModel (rankPR rawAsk rawMove)
open RelateCodeModel.ReadRank (moveJob desc link child_turn child_rank)
open ReadDispatch (historical)
open Static (Task Clause Calc)
open Static.Relate (readCase opening ask)
set_option maxHeartbeats 400000

open Static (endRules)
open Static.Relate (D Need)
open Aperture.Code (left)

open StockSetRefutePass (CodeRoof)
open ExtSetShelterShell (afterA leftRoof rightRoof shelter)
open Static (Piece)
variable {j : X → CodeRoof} {m n : X → Piece}

namespace ReadSet

def predicate (w : M) := Checked (level w) (lhs w) (rhs w) (frame w)
def lower (w : M) := pack (Aperture.PRA.P (level w)) (lhs w) (rhs w) (frame w)
def child (roof : M → M) (w : M) :=
  let v := lower w
  let a := first v
  let b := second v
  pack (level v) a b (readRoof (level v) (lhs v) (rhs v) a b (roof v))

theorem predicate_qf : QF (predicate (M:=M)) := by
  have done : QF (fun x : M => readDone x) := by
    unfold readDone Terminates launchM stateM pushM F consN pairN tri run
    pra_matrix
  have check : QF (fun x : M => treeCheckM (readVal (F x)) (G x) = O) := by
    unfold treeCheckM readVal closeVal launchM stateM pushM F G consN pairN tri run
    pra_matrix
  have job : Term (fun w : M => askJob (level w) (lhs w) (rhs w) (frame w)) := by
    unfold askJob rawAsk desc node2M consN level lhs rhs frame F G pairN tri
    pra_matrix
  have ctx : Term (frame (M:=M)) := by unfold frame G; pra_matrix
  have t := qfAt check (pairTerm job ctx)
  simp only [fstPair,sndPair] at t
  refine QF.imp ?_ (.imp ?_ (.imp ?_ (.imp ?_ (.conj (qfAt done job) t))))
  · unfold Stable Numeric.Safe liftSlot wfEM closedEM lhs F G pairN tri
    pra_matrix
  · unfold Stable Numeric.Safe liftSlot wfEM closedEM rhs F G pairN tri
    pra_matrix
  · unfold memM sPosM eqAt node1M consN level lhs rhs frame F G pairN tri
    pra_matrix
  · unfold memM sNegM eqAt node1M consN level lhs rhs frame F G pairN tri
    pra_matrix

def targetChild (v : M) :=
  let l := frame v
  let a := F l
  let b := F (G l)
  pack (level v) a b (readRoof (level v) (lhs v) (rhs v) a b (G (G (G (G l)))))

theorem target_term : Term (targetChild (M:=M)) := by
  let z := Rep.ofInput (id : SortTy × E × E × Link → _)
  let r := z.first.Relate_openAsk z.second.first z.second.second.first z.second.second.second
  have h := secondTerm (secondTerm (atTerm r.out.pr (show Term (fun x : M => x) by pra_matrix)))
  unfold r z at h
  simp only [readAsk_eval,Rep.Link_a,Rep.Link_b,Rep.Link_roof,Rep.fieldsLink,
    Rep_first_M,Rep_second_M,Rep_ofInput_M,sndPair] at h
  exact pairTerm (by unfold level F; pra_matrix) (pairTerm (by unfold frame F G; pra_matrix)
    (pairTerm (by unfold frame F G; pra_matrix) h))

theorem child_term (roof : M → M) (dir : M)
    (h : Term (fun w => RelateCodeModel.ReadRank.link (first w) (second w) dir (roof w))) :
    Term (child roof) := by
  have l : Term (lower (M:=M)) := by
    unfold lower pack level lhs rhs frame F G pairN tri
    pra_matrix
  have h₀ : Term (level (M:=M)) := by unfold level F; pra_matrix
  have h₁ : Term (lhs (M:=M)) := by unfold lhs F G; pra_matrix
  have h₂ : Term (rhs (M:=M)) := by unfold rhs F G; pra_matrix
  have k := termAt target_term (pairTerm h₀ (pairTerm h₁ (pairTerm h₂ h)))
  unfold targetChild level lhs rhs frame RelateCodeModel.ReadRank.link at k
  simp only [fstPair,sndPair] at k
  have result := termAt k l
  exact result

theorem left_term : Term (child (M:=M) L) := by
  let z := Rep.ofInput (id : CodeRoof → _)
  have h := atTerm z.Relate_goLeft.out.pr (show Term (fun x : M => x) by pra_matrix)
  unfold z at h
  simp only [left_eval,Rep_ofInput_M] at h
  exact child_term L Z h

theorem right_term : Term (child (M:=M) R) := by
  let z := Rep.ofInput (id : CodeRoof → _)
  have h := atTerm z.Relate_goRight.out.pr (show Term (fun x : M => x) by pra_matrix)
  unfold z at h
  simp only [right_eval,Rep_ofInput_M] at h
  exact child_term R O h

#print axioms left_term
#print axioms right_term
#print axioms predicate_qf
#print axioms target_term
end ReadSet
end StockSponsor.PRA.Delayed.Linked
