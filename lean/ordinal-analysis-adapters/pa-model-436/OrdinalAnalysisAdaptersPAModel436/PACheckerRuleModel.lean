import OrdinalAnalysisAdaptersPAModel436.PACheckerModel

/-! Literal arbitrary-model source proof composition for MP/gen and the
unconditional logical/arithmetical leaf constructors. No source proof
search enters the numerical rule equations. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formHeightPR termHeightPR formValidPR termValidPR safePR freePR formSubPR
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

@[pra_eval] theorem rowFld (tag i : Nat) (w : List M) : Aperture.PRA.eval (fld i) (rowVec tag w)=(w[i]?).getD Z := by
  exact fldModel ..
@[pra_eval] theorem rowHt {k : Nat} (a : PR k) (v : Fin k→M) : Aperture.PRA.eval (ht a) v=F (Aperture.PRA.eval a v) := htModel ..
@[pra_eval] theorem formOKModel {k : Nat} (a : PR k) (v : Fin k→M) : Aperture.PRA.eval (formOK a) v=at1 formValidPR (Aperture.PRA.eval a v) := by rw [formOK,oneE]
@[pra_eval] theorem termOKModel {k : Nat} (a : PR k) (v : Fin k→M) : Aperture.PRA.eval (termOK a) v=at1 termValidPR (Aperture.PRA.eval a v) := by rw [termOK,oneE]
@[pra_eval] theorem eqBitModel {k : Nat} (a b : PR k) (v : Fin k→M)
    (h : Aperture.PRA.eval a v=Aperture.PRA.eval b v) : Aperture.PRA.eval (eqBit a b) v=S Z := by rw [eqBit,eqIfSame _ _ _ _ _ h,constE];rfl

/-- Exact new row for literal generalization with dynamic variable, body
and child proof code, when the earlier child row is accepted. -/
theorem genRow (x q c h : M) (hq : at1 formValidPR q=S Z) (hn : h≠Z)
    (hc : at1 rows c=pairN h (G q)) :
    at1 rows (parentCode 1 [x,q,c])=pairN (S h) (pairN (lit 5) (pairN x (G q))) := by
  rw [parentCode,rowRuleModel 1 (by decide)]
  change Aperture.PRA.eval (rule 1) (rowVec 1 [x,q,c])=_
  let v := rowVec 1 [x,q,c]
  let C := lookupPrev (.proj 1) (.proj 0) (fld 2)
  have eC : Aperture.PRA.eval C v=pairN h (G q) := by
    simp only [C,v,priorFieldModel 1 2 [x,q,c] (by simp)]
    exact hc
  change Aperture.PRA.eval (checked 3 [formOK (fld 1),ht C,eqBit (raw C) (raw (fld 1))]
    (inc (ht C)) (all (fld 0) (raw (fld 1)))) v = _
  refine Eq.trans (checkedModel 1 [x,q,c] _ _ _ _ ?_) ?_
  case refine_2 =>
    change pairN (Aperture.PRA.eval (inc (ht C)) v) (Aperture.PRA.eval (all (fld 0) (raw (fld 1))) v)=_
    simp only [incE,htModel,eC,fstPair,all,binModel,rawModel,v,rowFld]
    rfl
  case refine_1 =>
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · change Aperture.PRA.eval (formOK (fld 1)) v≠Z
      simp only [formOKModel,v,rowFld]
      change at1 formValidPR q ≠ Z;rw [hq];exact Equations.nz _
    · change Aperture.PRA.eval (ht C) v≠Z
      rw [htModel,eC,fstPair];exact hn
    · change Aperture.PRA.eval (eqBit (raw C) (raw (fld 1))) v≠Z
      rw [eqBitModel]
      · exact Equations.nz _
      · simp only [rawModel,eC,sndPair,v,rowFld];rfl

/-- Actual source modus ponens with arbitrary numerical canonical body
codes and previously checked children, returning their exact proof height. -/
noncomputable def mmax (x y : M) : M := if x<ₚ y then y else x

@[pra_eval] theorem maxModel {k : Nat} (a b : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (maxPR a b) v=mmax (Aperture.PRA.eval a v) (Aperture.PRA.eval b v) := by
  unfold maxPR mmax
  split
  · apply ltIfYes; assumption
  · apply ltIfNo
    exact (leOrLt _ _).resolve_right (by assumption)

theorem mpRow (p q c d h k : M) (hp : at1 formValidPR p=S Z) (hq : at1 formValidPR q=S Z)
    (hn : h≠Z) (hk : k≠Z) (hc : at1 rows c=pairN h (pairN (lit 3) (pairN (G p) (G q))))
    (hd : at1 rows d=pairN k (G p)) :
    at1 rows (parentCode 0 [p,q,c,d])=pairN (S (mmax h k)) (G q) := by
  rw [parentCode,rowRuleModel 0 (by decide)]
  change Aperture.PRA.eval (rule 0) (rowVec 0 [p,q,c,d])=_
  let v := rowVec 0 [p,q,c,d]
  let C := lookupPrev (.proj 1) (.proj 0) (fld 2)
  let D := lookupPrev (.proj 1) (.proj 0) (fld 3)
  let a := raw (fld 0 : PR 2)
  let b := raw (fld 1 : PR 2)
  have eC : Aperture.PRA.eval C v=pairN h (pairN (lit 3) (pairN (G p) (G q))) := by simp only [C,v,priorFieldModel 0 2 [p,q,c,d] (by simp)];exact hc
  have eD : Aperture.PRA.eval D v=pairN k (G p) := by simp only [D,v,priorFieldModel 0 3 [p,q,c,d] (by simp)];exact hd
  change Aperture.PRA.eval (checked 4 [formOK (fld 0),formOK (fld 1),ht C,ht D,eqBit (raw C) (imp a b),eqBit (raw D) a]
    (inc (maxPR (ht C) (ht D))) b) v = _
  refine Eq.trans (checkedModel 0 [p,q,c,d] _ _ _ _ ?_) ?_
  case refine_2 =>
    change pairN (Aperture.PRA.eval (inc (maxPR (ht C) (ht D))) v) (Aperture.PRA.eval b v)=_
    simp only [incE,maxModel,htModel,eC,eD,fstPair,b,rawModel,v,rowFld];rfl
  case refine_1 =>
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · change Aperture.PRA.eval (formOK (fld 0)) v≠Z
      simp only [formOKModel,v,rowFld];change at1 formValidPR p ≠ Z;rw [hp];exact Equations.nz _
    · change Aperture.PRA.eval (formOK (fld 1)) v≠Z
      simp only [formOKModel,v,rowFld];change at1 formValidPR q ≠ Z;rw [hq];exact Equations.nz _
    · change Aperture.PRA.eval (ht C) v≠Z
      rw [htModel,eC,fstPair];exact hn
    · change Aperture.PRA.eval (ht D) v≠Z
      rw [htModel,eD,fstPair];exact hk
    · change Aperture.PRA.eval (eqBit (raw C) (imp a b)) v≠Z
      rw [eqBitModel]
      · exact Equations.nz _
      · simp only [rawModel,eC,sndPair,imp,binModel,a,b,v,rowFld];rfl
    · change Aperture.PRA.eval (eqBit (raw D) a) v≠Z
      rw [eqBitModel]
      · exact Equations.nz _
      · simp only [rawModel,eD,sndPair,a,v,rowFld];rfl

#print axioms genRow
#print axioms mpRow
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
