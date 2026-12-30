import StockD4LeafInfer
import StockD4SourceLegal
import StockModelCompilerMenu
import StockModelCutActualRow
import StockModelSourceRows
import StockModelCompilerAtlasBounds

/-! Genuine Cut-local reverse inference geometry in arbitrary PRA models.
The real source height supplies both child slots in the original inference
heap; successful root inference forces the authored pivot and both actual
ambient child rows to be live. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4RootCutGeometry
open Bridge Code StockSponsor.PRA
open StockD4LeafInfer (roh tagWord tags_miss)
open StockModelCutSource (cutWord field_cut)
open StockModelSourceGrammar (Parsed)
open StockIndexedSourcePRBounds (heightPR heightStep rootFuelPR matchGroup testTag srcTag srcField)
open StockIndexedSourcePRHeap (capPR scopePR)
open StockIndexedSourcePRInferRoot (wholeInfer inferenceStep)
open StockIndexedUnifiedPRRawRoles (big)
open StockModelEmptyGuardRoster (one_m two_m src_m)
open StockModelCutInferRow (wfBool)
open StockModelCutInference (row)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model field_model nth)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem height_nonzero (p : M) : at1 heightPR p ≠ Z := by
  rw [heightPR,appendPR_eq]
  let v := push p (push (at1 (StockIndexedUnifiedPRTable.tablePR heightStep) p) Fin.elim0)
  change eval heightStep v ≠ Z
  unfold heightStep matchGroup testTag
  simp only [chooseE,equalEval,incE]
  have both (a b c : M) (hb : b ≠ Z) (hc : c ≠ Z) : cond a b c ≠ Z := by
    by_cases e : a = Z
    · rw [e,condZ]; exact hb
    · rw [condNZ e]; exact hc
  repeat' first | exact Equations.nz _ | apply both | split

theorem tag_cut (A L R : M) : tagWord (cutWord A L R) = lit 8 := by
  unfold tagWord cutWord consN
  rw [predS,fstPair]

theorem height_cut (A L R : M) (parse : Parsed .proof (cutWord A L R)) :
    let l := at1 heightPR L
    let r := at1 heightPR R
    at1 heightPR (cutWord A L R) = S (if l ≤ₚ r then r else l) := by
  intro l r
  let p := cutWord A L R
  let v := push p (push (at1 (StockIndexedUnifiedPRTable.tablePR heightStep) p) Fin.elim0)
  have v0 : v 0 = p := rfl
  have v1 : v 1 = at1 (StockIndexedUnifiedPRTable.tablePR heightStep) p := rfl
  have t : eval (srcTag (.proj 0)) v = lit 8 := by rw [StockD4LeafInfer.tag_eval,Equations.proj,v0,tag_cut]
  have q1 := tags_miss (M:=M) 8 [2,3,6,7,13,14,17,18] (by decide)
  have q2 := tags_miss (M:=M) 8 [4,5,9,10,12] (by decide)
  have q3 := tags_miss (M:=M) 8 [19,20,21,22] (by decide)
  have fields := field_cut A L R
  have shapeL : eval (srcField (.proj 0) 1) v = L := by
    unfold srcField
    rw [field_model,oneE,oneE,Equations.proj,v0,gE,predE]
    unfold p cutWord consN
    rw [predS,sndPair]
    exact fields.2.1
  have shapeR : eval (srcField (.proj 0) 2) v = R := by
    unfold srcField
    rw [field_model,oneE,oneE,Equations.proj,v0,gE,predE]
    unfold p cutWord consN
    rw [predS,sndPair]
    exact fields.2.2
  have lower := StockModelCutSource.cut_fields A L R parse
  rw [heightPR,appendPR_eq]
  change eval heightStep v = _
  unfold heightStep matchGroup testTag
  simp only [chooseE,oneE,t,q1,q2,q3,condZ,equalEval,const_model,ite_true,incE]
  unfold big
  rw [chooseE,subE,StockActualTable.prior_exact heightStep (.proj 0) (srcField (.proj 0) 1) (.proj 1) v (by rw [Equations.proj,Equations.proj,v0,v1]; rfl)
    (by rw [Equations.proj,v0,shapeL]; exact lower.2.2.2.1),
    StockActualTable.prior_exact heightStep (.proj 0) (srcField (.proj 0) 2) (.proj 1) v
      (by rw [Equations.proj,Equations.proj,v0,v1]; rfl) (by rw [Equations.proj,v0,shapeR]; exact lower.2.2.2.2),
    shapeL,shapeR]
  by_cases h : l ≤ₚ r
  · rw [ite_eq_left h]
    change S (cond (l ⊖ₚ r) r l) = S r
    rw [show l ⊖ₚ r = Z from h,condZ]
  · rw [ite_eq_right h]
    change S (cond (l ⊖ₚ r) r l) = S l
    rw [condNZ h]

theorem cap_eq (p c : M) :
    at1 capPR (roh p c) = at1 StockD4TermSort.powTwo (at1 heightPR p) := by
  rw [capPR,rootFuelPR,one_m,one_m,one_m,src_m]
  have v : at1 (StockIndexedUnifiedPRArithmetic.field (.proj 0) 1) (roh p c) = nth (roh p c) 1 := by
    unfold at1
    rw [field_model,Equations.proj]
    rfl
  rw [v,show nth (roh p c) 1 = p by simp only [roh,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]]
  rfl

theorem pow_spread (n : M) :
    at1 StockD4TermSort.powTwo n = StockModelCompilerAtlasBounds.spread n O := by
  refine Model.induction (fun i => at1 StockD4TermSort.powTwo i =
    StockModelCompilerAtlasBounds.spread i O) (by unfold StockModelCompilerAtlasBounds.spread run; pra_matrix)
      ?_ ?_ n
  · rw [StockD4TermSortNominal.power_zero,StockModelCompilerAtlasBounds.spread_zero]
  · intro j h
    rw [StockD4TermSortNominal.power_succ,StockModelCompilerAtlasBounds.spread_last,h]

theorem cap_cut (A L R c : M) (parse : Parsed .proof (cutWord A L R)) :
    (lit 4 : M) ≤ₚ at1 capPR (roh (cutWord A L R) c) := by
  have lower : (lit 2 : M) ≤ₚ at1 heightPR (cutWord A L R) := by
    rw [height_cut A L R parse]
    change S (S Z) ≤ₚ _
    apply leSucc
    have posH (p : M) : S (Z : M) ≤ₚ at1 heightPR p := by
      rw [← pos (height_nonzero p)]
      exact leSucc (leZ _)
    split
    · exact posH R
    · exact posH L
  have pay := StockModelCompilerAtlasBounds.mono_rank _ _ (O : M) lower
  rw [← pow_spread,← pow_spread,← cap_eq _ c] at pay
  have small : at1 StockD4TermSort.powTwo (lit 2 : M) = lit 4 := by
    change at1 StockD4TermSort.powTwo (S (S Z)) = _
    rw [StockD4TermSortNominal.power_succ,StockD4TermSortNominal.power_succ,
      StockD4TermSortNominal.power_zero]
    change ((S Z ⊕ₚ S Z) ⊕ₚ (S Z ⊕ₚ S Z)) = _
    simp only [addS,addZ]
    rfl
  rw [small] at pay
  exact pay

theorem inferred_row (A L R c : M) (parse : Parsed .proof (cutWord A L R)) :
    let p := cutWord A L R
    let cfg := roh p c
    at1 wholeInfer cfg =
      row (wfBool A c) A (StockModelCutActualRow.ancestor cfg O Z)
        (StockModelCutActualRow.ancestor cfg O O) := by
  intro p cfg
  have fit := cap_cut A L R c parse
  have o0 : S (StockModelReverseHeap.child (O : M) Z) = lit 3 := by
    unfold StockModelReverseHeap.child
    change S ((S Z ⊕ₚ S Z) ⊕ₚ Z) = _
    rw [addZ,addS,addZ]
    rfl
  have o1 : S (StockModelReverseHeap.child (O : M) O) = lit 4 := by
    unfold StockModelReverseHeap.child
    change S ((S Z ⊕ₚ S Z) ⊕ₚ S Z) = _
    rw [addS,addZ,addS,addZ]
    rfl
  have spare : S (O : M) ≤ₚ lit 4 := leTrans (leStep (lit 2)) (leStep (lit 3))
  have room : S (O : M) ≤ₚ at1 capPR cfg := leTrans spare fit
  have rt : at2 scopePR O cfg = S (pairN c p) := by
    rw [StockModelScopeChild.root]
    dsimp only [cfg]
    simp only [roh,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  have out := StockModelCutActualRow.exact cfg O c A L R parse oneNeZero room
    (by rw [o0]; exact leTrans (leStep _) fit)
    (by rw [o1]; exact fit) rt
  change _ = row _ _ _ _ at out
  have run : at1 wholeInfer cfg =
      StockModelInferTableAt.result inferenceStep cfg (StockModelCutActualRow.addr cfg O) := by
    unfold at1 wholeInfer
    rw [twoE,oneE,oneE,oneE,Equations.proj,predE,predE]
    change StockModelInferTableAt.result inferenceStep cfg (P (P (at1 capPR cfg))) = _
    unfold StockModelCutActualRow.addr StockModelReverseHeap.order
    rw [show (S (O : M)) = S (S Z) from rfl,subS,subS,subZ]
  rw [run]
  exact out

theorem live_rows (A L R c b : M) (parse : Parsed .proof (cutWord A L R))
    (valid : at1 StockSponsor.Static.Occurrence.inferAt.out.pr
      (pairN (cutWord A L R) (pairN c b)) ≠ Z) :
    let cfg := roh (cutWord A L R) c
    at2 StockIndexedSourcePRWell.wfPR A c = O ∧
      StockModelCutActualRow.ancestor cfg O Z ≠ Z ∧ StockModelCutActualRow.ancestor cfg O O ≠ Z := by
  intro cfg
  rw [StockModelCutRootSequent.infer_model] at valid
  change at1 wholeInfer cfg ≠ Z at valid
  rw [inferred_row A L R c parse] at valid
  rw [StockModelCutInference.model] at valid
  have bit : wfBool A c = O := by
    by_cases h : wfBool A c = O
    · exact h
    · rw [ite_eq_right h] at valid
      exact False.elim (valid rfl)
  rw [ite_eq_left bit] at valid
  have first : StockModelCutActualRow.ancestor cfg O Z ≠ Z := by
    intro h
    rw [h,condZ] at valid
    exact valid rfl
  rw [condNZ first] at valid
  have second : StockModelCutActualRow.ancestor cfg O O ≠ Z := by
    intro h
    rw [h,condZ] at valid
    exact valid rfl
  refine ⟨?_,first,second⟩
  unfold wfBool at bit
  exact ite_one_iff.mp bit

#print axioms height_cut
#print axioms inferred_row
#print axioms live_rows

theorem asks (A L R c b : M) :
    let w := pairN (cutWord A L R) (pairN c b)
    at2 StockModelCompilerAtlas.askAt w Z = S (pairN L (pairN c b)) ∧
    at2 StockModelCompilerAtlas.askAt w O = S (pairN R (pairN c b)) := by
  intro w
  let p := cutWord A L R
  have tag : at1 StockSponsor.Static.Rules.opcode w = lit 8 := by
    rw [StockModelCompilerZero.opcode]
    exact headCons _ _
  obtain ⟨d,bill,chosen,l,r⟩ := StockModelCompilerArm.binary_same 8
    (show StockModelCompilerTwo.binaryTag 8 from .inl rfl)
  let f := StockModelCompilerArm.same (StockModelCompilerArm.leftSlot 8)
  let g := StockModelCompilerArm.same (StockModelCompilerArm.rightSlot 8)
  have calls := StockModelCompilerAtlas.arityTwo w 8 d tag chosen f g bill l r
  have argL : nth p 2 = L := by
    unfold p cutWord
    simp only [StockWordFields.nth,StockWordFields.tailN,tailCons]
    exact (field_cut A L R).2.1
  have argR : nth p 3 = R := by
    unfold p cutWord
    simp only [StockWordFields.nth,StockWordFields.tailN,tailCons]
    exact (field_cut A L R).2.2
  -- Read both branches from the same selected actual source mode.
  constructor
  · rw [calls.1]
    unfold f w
    rw [StockModelCompilerArm.same_value]
    change S (pairN (nth p 2) (pairN c b)) = _
    rw [argL]
  · rw [calls.2]
    unfold g w
    rw [StockModelCompilerArm.same_value]
    change S (pairN (nth p 3) (pairN c b)) = _
    rw [argR]

theorem scopes (A L R c : M) (parse : Parsed .proof (cutWord A L R)) :
    let r := roh (cutWord A L R) c
    at2 scopePR (StockModelReverseHeap.child O Z) r = S (pairN c L) ∧
    at2 scopePR (StockModelReverseHeap.child O O) r = S (pairN c R) := by
  intro r
  have root : at2 scopePR O r = S (pairN c (cutWord A L R)) := by
    rw [StockModelScopeChild.root]
    simp only [r,roh,StockWordFields.nth,StockWordFields.tailN,tailCons,headCons]
  have q := StockModelCutRoutes.real_children A L R c parse
  constructor
  · rw [StockModelScopeChild.exact r O Z (.inl rfl) oneNeZero,root,condS,predS]
    exact q.1
  · rw [StockModelScopeChild.exact r O O (.inr rfl) oneNeZero,root,condS,predS]
    exact q.2

#print axioms asks
#print axioms scopes

theorem down (A L R c b a x : M) (parse : Parsed .proof (cutWord A L R))
    (parent : at1 StockD4SourceLegal.valid (pairN (cutWord A L R) (pairN c b)) = O)
    (arm : a = Z ∨ a = O)
    (ask : at2 StockModelCompilerAtlas.askAt (pairN (cutWord A L R) (pairN c b)) a = S x)
    (reroot : at1 StockIndexedSourcePRInferRoot.wholeInfer (roh (F x) (F (G x))) =
      StockModelCutActualRow.ancestor (roh (cutWord A L R) c) O a) :
    at1 StockD4SourceLegal.valid x = O := by
  have pf := (StockD4SourceLegal.actual _ _ _).mp parent
  have h := live_rows A L R c b parse pf.2.1
  have args := asks A L R c b
  have children := StockModelCutSource.cut_fields A L R parse
  rcases arm with ez|eo
  · rw [ez,args.1] at ask
    have ex := Equations.inj _ _ ask
    subst x
    apply (StockD4SourceLegal.actual _ _ _).mpr
    refine ⟨children.2.1,?_,pf.2.2⟩
    rw [StockModelCutRootSequent.infer_model]
    rw [fstPair,sndPair,fstPair,ez] at reroot
    change at1 wholeInfer (roh L c) ≠ Z
    rw [reroot]
    exact h.2.1
  · rw [eo,args.2] at ask
    have ex := Equations.inj _ _ ask
    subst x
    apply (StockD4SourceLegal.actual _ _ _).mpr
    refine ⟨children.2.2.1,?_,pf.2.2⟩
    rw [StockModelCutRootSequent.infer_model]
    rw [fstPair,sndPair,fstPair,eo] at reroot
    change at1 wholeInfer (roh R c) ≠ Z
    rw [reroot]
    exact h.2.2

#print axioms down

end Aperture.PRA.StockD4RootCutGeometry
