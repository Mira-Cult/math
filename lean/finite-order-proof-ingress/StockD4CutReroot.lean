import StockD4InferReroot
import StockD4RootCutGeometry

/-! A genuine selected Cut child reroots the actual historical inference
machine at the same ordered scope. No erased endpoint or replaced source
program is used. Remaining premises are just verified heap readiness. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4CutReroot
open Bridge Code StockSponsor.PRA
open StockD4LeafInfer (roh)
open StockModelCutSource (cutWord)
open StockModelSourceGrammar (Parsed)
open StockD4InferReroot (readiness rhs seen)
open StockIndexedSourcePRHeap (capPR scopePR)
open StockIndexedSourcePRInferRoot (wholeInfer inferenceStep)
open StockModelReverseHeap (child)
open StockModelEmptyGuardRoster (one_m)
open StockWordFields (nth)
variable {M : Type} [Ops M] [Model M]

theorem root_rhs (r : M) : at1 wholeInfer r = rhs r O := by
  unfold at1 wholeInfer
  rw [twoE,oneE,oneE,oneE,Equations.proj,predE,predE]
  change StockModelInferTableAt.result inferenceStep r
    (P (P (at1 capPR r))) = _
  unfold rhs StockModelSourceRows.addr StockModelReverseHeap.order
  rw [show (S (O : M)) = S (S Z) from rfl,subS,subS,subZ]

theorem at_root (p c : M) : seen (roh p c) O = S (pairN c p) := by
  unfold seen
  rw [StockModelScopeChild.root]
  simp only [roh,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem root_fits (p c : M) : (O : M) <ₚ at1 capPR (roh p c) := by
  rw [StockD4RootCutGeometry.cap_eq]
  have live := StockD4RootCutGeometry.height_nonzero p
  let k := P (at1 StockIndexedSourcePRBounds.heightPR p)
  have h : S k = at1 StockIndexedSourcePRBounds.heightPR p := pos live
  rw [← h,StockD4TermSortNominal.power_succ]
  have n := StockD4TermSortNominal.enough k
  have b : S (O : M) = O ⊕ₚ O := by
    change S O = O ⊕ₚ S Z
    rw [addS,addZ]
  unfold LTh
  rw [b]
  exact leTrans (leAddRight n O) (leAddLeft _ n)

theorem value (A L R c : M) (parse : Parsed .proof (cutWord A L R))
    (ra : readiness (roh (cutWord A L R) c))
    (rl : readiness (roh L c)) (rr : readiness (roh R c)) :
    let cfg := roh (cutWord A L R) c
    at1 wholeInfer (roh L c) = StockModelCutActualRow.ancestor cfg O Z ∧
      at1 wholeInfer (roh R c) = StockModelCutActualRow.ancestor cfg O O := by
  intro cfg
  have sc := StockD4RootCutGeometry.scopes A L R c parse
  have cap := StockD4RootCutGeometry.cap_cut A L R c parse
  have holds (p a : M) (r : readiness (roh p c))
      (fits : child O a <ₚ at1 capPR cfg)
      (same : seen cfg (child O a) = S (pairN c p)) :
      at1 wholeInfer (roh p c) = StockModelCutActualRow.ancestor cfg O a := by
    rw [root_rhs]
    symm
    change rhs cfg (child O a) = _
    exact StockD4InferReroot.exact cfg (roh p c) (child O a) O ra r fits
      (root_fits p c) (by rw [same]; exact Equations.nz _) (same.trans (at_root p c).symm)
  constructor
  · apply holds L Z rl _ sc.1
    change S ((S Z ⊕ₚ S Z) ⊕ₚ Z) ≤ₚ _
    rw [addZ,addS,addZ]
    exact leTrans (leStep (lit 3)) cap
  · apply holds R O rr _ sc.2
    change S ((S Z ⊕ₚ S Z) ⊕ₚ S Z) ≤ₚ _
    rw [addS,addZ,addS,addZ]
    exact cap

theorem down (A L R c b a x : M) (parse : Parsed .proof (cutWord A L R))
    (ra : readiness (roh (cutWord A L R) c))
    (rl : readiness (roh L c)) (rr : readiness (roh R c))
    (parent : at1 StockD4SourceLegal.valid (pairN (cutWord A L R) (pairN c b)) = O)
    (arm : a = Z ∨ a = O)
    (ask : at2 StockModelCompilerAtlas.askAt (pairN (cutWord A L R) (pairN c b)) a = S x) :
    at1 StockD4SourceLegal.valid x = O := by
  apply StockD4RootCutGeometry.down A L R c b a x parse parent arm ask
  have v := value A L R c parse ra rl rr
  have h := StockD4RootCutGeometry.asks A L R c b
  rcases arm with e|e
  · rw [e,h.1] at ask
    have eq := Equations.inj _ _ ask
    rw [← eq,fstPair,sndPair,fstPair,e]
    exact v.1
  · rw [e,h.2] at ask
    have eq := Equations.inj _ _ ask
    rw [← eq,fstPair,sndPair,fstPair,e]
    exact v.2

#print axioms value
#print axioms down
end Aperture.PRA.StockD4CutReroot
