import StockD4TermSort
import StockD4CodeThin
import StockModelInferTableAt
/-! Strict term and ordered signed-frame apertures for the shared checker.
The traversal functions are exactly the previous request expander and stack.
No old first-match choice or rendered proof is consulted. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4FrameSort
open Bridge Code StockSponsor.PRA
open StockD4TermSort (walk expect accept budget verifySort)
open StockD4CodeHeader (and_eval eq_eval)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (valuePR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRTableAt (three)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def verifyKindAt : PR 3 :=
  let g := PR.proj 0
  let k := PR.proj 1
  let w := PR.proj 2
  let start := accept (pushPR (expect w g k) .zero)
  let finish := two (iterate walk) (budget w) start
  pAnd (one first finish) (pEq (one second finish) .zero)
def verifyFormula : PR 1 := three verifyKindAt .zero (inc .zero) (.proj 0)
def checkSigned : PR 1 :=
  let a := PR.proj 0
  let b := field a 1
  let oneSign := fun t => pAnd (pEq a (pNode1 t b)) (one verifyFormula b)
  matchTag a 17 (oneSign 17) (matchTag a 18 (oneSign 18) .zero)

def badRow : PR 2 :=
  eqIf (one checkSigned (valuePR (.proj 0) (.proj 1))) (inc .zero) .zero (inc .zero)
def frameOk : PR 1 :=
  eqIf (two (firstBadPR badRow) (one lenPR (.proj 0)) (.proj 0)) .zero (inc .zero) .zero

theorem formula_eval (w : M) : at1 verifyFormula w = at3 verifyKindAt Z O w := by
  unfold at1 verifyFormula
  rw [StockModelInferTableAt.at_three,Equations.zero,incE,Equations.zero,Equations.proj]
  rfl

theorem signed_pos (a : M) :
    at1 checkSigned (sPosM a) = O ↔ at3 verifyKindAt Z O a = O := by
  let v := push (sPosM a) Fin.elim0
  have v0 : v 0 = sPosM a := rfl
  change eval checkSigned v = O ↔ _
  rw [checkSigned,pMatchIte,Equations.proj,v0,
    show fieldM (sPosM a) 0 = lit 17 from fieldM_node1_0 17 a,ite_eq_left rfl,
    and_eval,eq_eval,pNode1E,oneE,fieldE,Equations.proj,v0,
    show fieldM (sPosM a) 1 = a from fieldM_node1_1 17 a,formula_eval]
  exact ⟨And.right,fun t => ⟨rfl,t⟩⟩

theorem signed_neg (a : M) :
    at1 checkSigned (sNegM a) = O ↔ at3 verifyKindAt Z O a = O := by
  let v := push (sNegM a) Fin.elim0
  have v0 : v 0 = sNegM a := rfl
  change eval checkSigned v = O ↔ _
  rw [checkSigned,pMatchIte,Equations.proj,v0,
    show fieldM (sNegM a) 0 = lit 18 from fieldM_node1_0 18 a,
    ite_eq_right (lit_ne (by decide : 18 ≠ 17)),pMatchIte,Equations.proj,v0,
    show fieldM (sNegM a) 0 = lit 18 from fieldM_node1_0 18 a,ite_eq_left rfl,
    and_eval,eq_eval,pNode1E,oneE,fieldE,Equations.proj,v0,
    show fieldM (sNegM a) 1 = a from fieldM_node1_1 18 a,formula_eval]
  exact ⟨And.right,fun t => ⟨rfl,t⟩⟩

theorem bad_row (i F : M) :
    at2 badRow i F = Z ↔ at1 checkSigned (valAtM i F) = O := by
  let v := push i (push F Fin.elim0)
  have v0 : v 0 = i := rfl
  have v1 : v 1 = F := rfl
  have q : eval (one checkSigned (valuePR (.proj 0) (.proj 1))) v =
      at1 checkSigned (valAtM i F) := by
    rw [oneE,StockRawAppend.value_model,Equations.proj,Equations.proj,v0,v1]
    rfl
  have one : eval (inc (.zero : PR 2)) v = O := by rw [incE,Equations.zero]; rfl
  change eval badRow v = Z ↔ _
  unfold badRow
  by_cases e : at1 checkSigned (valAtM i F) = O
  · rw [eqIfSame _ _ _ _ _ (q.trans (e.trans one.symm)),Equations.zero]
    exact ⟨fun _ => e,fun _ => rfl⟩
  · rw [eqIfDiff _ _ _ _ _ (by intro h; exact e (q.symm.trans (h.trans one))),one]
    exact ⟨fun h => False.elim (oneNeZero h),fun h => False.elim (e h)⟩

theorem safe (F : M) :
    at1 frameOk F = O ↔ ∀ i : M, i <ₚ at1 lenPR F → at1 checkSigned (valAtM i F) = O := by
  let v := push F Fin.elim0
  have v0 : v 0 = F := rfl
  have q : eval (two (firstBadPR badRow) (one lenPR (.proj 0)) (.proj 0)) v =
      at2 (firstBadPR badRow) (at1 lenPR F) F := by rw [twoE,oneE,Equations.proj,v0]
  change eval frameOk v = O ↔ _
  unfold frameOk
  by_cases good : at2 (firstBadPR badRow) (at1 lenPR F) F = Z
  · rw [eqIfSame _ _ _ _ _ (by rw [q,Equations.zero]; exact good),incE,Equations.zero]
    have all := (StockD4CodeThin.none_iff badRow F (at1 lenPR F)).mp good
    exact ⟨fun _ i lt => (bad_row i F).mp (all i lt),fun _ => rfl⟩
  · rw [eqIfDiff _ _ _ _ _ (by rw [q,Equations.zero]; exact good),Equations.zero]
    refine ⟨fun f => False.elim (zeroNeOne f),fun all => False.elim (good ?_)⟩
    exact (StockD4CodeThin.none_iff badRow F (at1 lenPR F)).mpr
      (fun i lt => (bad_row i F).mpr (all i lt))

#print axioms signed_pos
#print axioms signed_neg
#print axioms safe
end Aperture.PRA.StockD4FrameSort
