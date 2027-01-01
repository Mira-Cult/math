import OrdinalAnalysisAdaptersPAClockReflection436.ProperDispatchCases
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Actual cell readout from the literal rectangular course. -/
def sheetCell {k:Nat} (L:CoreLeafOps) (N q j : PR k) : PR k :=
  three tableReadPR (two (paramCoursePR (dispatchRow L)) q N) (inc N) j

theorem sheetCellExact {k:Nat} (L:CoreLeafOps) (N q j : PR k) (v:Fin k→M)
    (h : eval j v ≤ₚ eval N v) :
    eval (sheetCell L N q j) v=fixedCell L (eval N v) (eval q v) (eval j v) := by
  unfold sheetCell
  rw [Aperture.PRA.Packed.Parametric.threeEActual,twoE,incE]
  exact fixedRowRead _ _ _ _ (leSucc h)

def sheetTest (L:CoreLeafOps) (leaf:PR 1) : PR 2 :=
  let j : PR 2 := .proj 0
  let q := one first (.proj 1)
  let N := one first (one second (.proj 1))
  let N' := one second (one second (.proj 1))
  let e := eqIf (sheetCell L N q j) (sheetCell L N' q j) (constant 1) .zero
  ltIf N q (constant 1) (ltIf N' q (constant 1) (ltIf N' j (constant 1)
    (eqIf (one (properCorePR leaf) q) (constant 1) e (constant 1))))

/-- Universal in one actual bounded row; the scan is a PR Boolean,
not an infinitary proposition used as a PRA induction hypothesis. -/
def sheetRowTest (L:CoreLeafOps) (leaf:PR 1) : PR 2 :=
  two (every (sheetTest L leaf)) (inc (one first (.proj 1)))
    (pair (.proj 0) (.proj 1))

theorem sheetTestExact (L:CoreLeafOps) (leaf:PR 1) (N N' q j:M) (hj:j≤ₚN):
    at2 (sheetTest L leaf) j (pairN q (pairN N N'))=O ↔
    (q≤ₚN → q≤ₚN' → j≤ₚN' → properCore leaf q →
      fixedCell L N q j=fixedCell L N' q j) := by
  let v:=push j (push (pairN q (pairN N N')) Fin.elim0)
  let qP:PR 2:=one first (.proj 1)
  let nP:PR 2:=one first (one second (.proj 1))
  let n'P:PR 2:=one second (one second (.proj 1))
  have eqQ:eval qP v=q:=by unfold qP; simp only [oneE,Equations.proj];change F (pairN q (pairN N N'))=q;rw [fstPair]
  have eqN:eval nP v=N:=by unfold nP;simp only [oneE,Equations.proj,gE];change F (G (pairN q (pairN N N')))=N;rw [sndPair,fstPair]
  have eqN':eval n'P v=N':=by unfold n'P;simp only [oneE,Equations.proj,gE];change G (G (pairN q (pairN N N')))=N';rw [sndPair,sndPair]
  have eqJ:eval (.proj (0:Fin 2)) v=j:=by rw [Equations.proj];rfl
  change eval (sheetTest L leaf) v=O ↔ _
  unfold sheetTest
  dsimp only
  change eval (ltIf nP qP (constant 1) _) v=O ↔ _
  by_cases hQ:q≤ₚN
  · rw [ltIfNo _ _ _ _ _ (by rw [eqQ,eqN];exact hQ)]
    by_cases hQ':q≤ₚN'
    · rw [ltIfNo _ _ _ _ _ (by rw [eqQ,eqN'];exact hQ')]
      by_cases hj':j≤ₚN'
      · rw [ltIfNo _ _ _ _ _ (by rw [eqJ,eqN'];exact hj')]
        rw [eqIfE',oneE,eqQ,constE]
        change (if properCore leaf q then eval (eqIf (sheetCell L nP qP (.proj 0)) (sheetCell L n'P qP (.proj 0)) (constant 1) .zero) v else O)=O ↔ _
        by_cases h:properCore leaf q
        · rw [ite_eq_left h,eqIfE',sheetCellExact L nP qP (.proj 0) v (by rw [eqJ,eqN];exact hj),
              sheetCellExact L n'P qP (.proj 0) v (by rw [eqJ,eqN'];exact hj'),eqJ,eqQ,eqN,eqN',constE,Equations.zero]
          split <;> simp_all [show (Z:M)≠O from fun z=>Equations.nz _ z.symm]; rfl
        · rw [ite_eq_right h]
          simp [h]
      · rw [ltIfYes _ _ _ _ _ (by rw [eqN',eqJ];exact (leOrLt j N').resolve_left hj'),constE]
        simp [hj'];rfl
    · rw [ltIfYes _ _ _ _ _ (by rw [eqN',eqQ];exact (leOrLt q N').resolve_left hQ'),constE]
      simp [hQ'];rfl
  · rw [ltIfYes _ _ _ _ _ (by rw [eqN,eqQ];exact (leOrLt q N).resolve_left hQ),constE]
    simp [hQ];rfl

theorem sheetRowTestExact (L:CoreLeafOps) (leaf:PR 1)(N N' q:M):
    at2 (sheetRowTest L leaf) q (pairN N N')=O ↔
      ∀ j, j≤ₚN → q≤ₚN → q≤ₚN' → j≤ₚN' → properCore leaf q →
        fixedCell L N q j=fixedCell L N' q j := by
  unfold sheetRowTest at2
  rw [twoE,incE,oneE,Equations.proj,pairE,Equations.proj,Equations.proj]
  change at2 (every (sheetTest L leaf)) (S (F (pairN N N'))) (pairN q (pairN N N'))=O ↔ _
  rw [fstPair,everyIff]
  constructor
  · intro h j hj
    exact (sheetTestExact L leaf N N' q j hj).mp (h j (leSucc hj))
  · intro h j hj
    exact (sheetTestExact L leaf N N' q j (lePred hj)).mpr (h j (lePred hj))

/-- For the admitted literal finite proof term the selected dispatcher
result is independent of the size of the rectangular course sheet,
provided both dimensions cover its stored inversion index and the
requested reply. The proof uses internal bounded Boolean induction. -/
theorem fixedCellCoherent (L:CoreLeafOps) (leaf:PR 1) (N N':M)
    (hN:O≤ₚN)(hN':O≤ₚN') :
    ∀ q j, q≤ₚN → q≤ₚN' → j≤ₚN → j≤ₚN' → properCore leaf q →
      fixedCell L N q j=fixedCell L N' q j := by
  have H:∀ q, at2 (sheetRowTest L leaf) q (pairN N N')=O := by
    apply strongBool
    intro q ih
    apply (sheetRowTestExact L leaf N N' q).mpr
    intro j hj hq hq' hj' hp
    have old (p i:M) (hlt:p<ₚq)(hpi:properCore leaf p)(hi:i≤ₚN)(hi':i≤ₚN'):
        fixedCell L N p i=fixedCell L N' p i :=
      (sheetRowTestExact L leaf N N' p).mp (ih p hlt) i hi
        (leTrans (leTrans (leStep _) hlt) hq) (leTrans (leTrans (leStep _) hlt) hq') hi' hpi
    cases properCoreRead leaf q hp with
    | resource tag _ _ => rw [fixedCellResource _ _ _ _ tag,fixedCellResource _ _ _ _ tag]
    | acc tag _ _ _ _ => rw [fixedCellAcc _ _ _ _ tag,fixedCellAcc _ _ _ _ tag]
    | cut tag _ _ _ _ _ _ _ => rw [fixedCellCut _ _ _ _ tag,fixedCellCut _ _ _ _ tag]
    | invert tag lt hc _ _ eq =>
      have hu:=invertAuxLe q eq
      rw [fixedCellInvert _ _ _ _ tag lt (leTrans hu hq) hj,
          fixedCellInvert _ _ _ _ tag lt (leTrans hu hq') hj']
      rw [old _ j lt hc hj hj']
      let i:=iPick (uM q) (dM q) (getRule (fixedCell L N' (lM q) j)) j
      have hi:i≤ₚN:=iPickBound _ _ _ _ _ (leTrans hu hq) hj
      have hi':i≤ₚN':=iPickBound _ _ _ _ _ (leTrans hu hq') hj'
      rw [old _ i lt hc hi hi']
    | reduce tag _ lt _ hc _ _ _ _ _ =>
      rw [fixedCellReduce _ _ _ _ tag lt hN hj,fixedCellReduce _ _ _ _ tag lt hN' hj']
      rw [old _ j lt hc hj hj',old _ Z lt hc (leZ _) (leZ _),old _ O lt hc hN hN']
    | elim tag lt hc _ =>
      rw [fixedCellElim _ _ _ _ tag lt hN hj,fixedCellElim _ _ _ _ tag lt hN' hj']
      rw [old _ j lt hc hj hj',old _ Z lt hc (leZ _) (leZ _),old _ O lt hc hN hN']
    | source tag _ => rw [fixedCellSource _ _ _ _ tag,fixedCellSource _ _ _ _ tag]
  intro q j hq hq' hj hj' hp
  exact (sheetRowTestExact L leaf N N' q).mp (H q) j hj hq hq' hj' hp

#print axioms fixedCellCoherent
end PALogic.Spec.PA.Signed.Preproof
