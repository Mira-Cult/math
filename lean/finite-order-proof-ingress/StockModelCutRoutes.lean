import StockModelCutSource
import StockLegacyInitGate
import SourceProofTransport.Indexed.StockIndexedSourcePRRoute

/-! Exact model reflection of the existing source path router on a
genuine parsed Cut. Nonstandard child words are not converted to Pf. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutRoutes
open Bridge Code
open StockLegacyInitGate (equalEval)
open StockModelCutSource (cutWord field_cut)
open StockModelSourceGrammar (Parsed cannot_zero vec)
open StockWordFields (const_model field_model)
open StockStackGo (lit_eq)
open StockIndexedSourcePRBounds (srcTag srcField matchGroup inTags testTag)
open StockIndexedSourcePRRoute (childPtr nextCtx stateChildPR)
variable {M : Type} [Ops M] [Model M]

theorem inTags_model (xs : List Nat) (t : Nat) :
    at1 (inTags xs) (lit t : M) = if t ∈ xs then O else Z := by
  induction xs with
  | nil =>
    change eval (.zero : PR 1) (push (lit t : M) Fin.elim0) = Z
    rw [Equations.zero]
  | cons h xs ih =>
    let v := push (lit t : M) Fin.elim0
    have h0 : v 0 = lit t := rfl
    change eval (inTags (h::xs)) v = _
    unfold inTags
    rw [equalEval,Equations.proj,h0,const_model,lit_eq,incE,Equations.zero]
    have eval_ih := ih
    change eval (inTags xs) v = _ at eval_ih
    rw [eval_ih]
    by_cases same : t = h <;> simp [same,O]

theorem group {k : Nat} (x : PR k) (xs : List Nat) (yes no : PR k) (v : Fin k → M)
    {t : Nat} (h : eval x v = lit t) :
    eval (matchGroup x xs yes no) v = if t ∈ xs then eval yes v else eval no v := by
  rw [matchGroup,chooseE,oneE,h,inTags_model]
  by_cases m : t ∈ xs
  · rw [ite_eq_left m,ite_eq_left m,condNZ (show (O : M) ≠ Z from Equations.nz _)]
  · rw [ite_eq_right m,ite_eq_right m,condZ]

theorem tag {k : Nat} (x : PR k) (v : Fin k → M) (A L R : M)
    (h : eval x v = cutWord A L R) : eval (srcTag x) v = lit 8 := by
  rw [srcTag,oneE,oneE,h]
  exact headCons _ _

theorem fld {k : Nat} (x : PR k) (v : Fin k → M) (A L R : M) (i : Nat)
    (h : eval x v = cutWord A L R) :
    eval (srcField x i) v = StockWordFields.nth (vec [A,L,R]) i := by
  rw [srcField,field_model,oneE,oneE,h]
  change StockWordFields.nth (tail (cutWord A L R)) i = _
  rw [cutWord,tailCons]

theorem child_left (A L R : M) : at2 childPtr (cutWord A L R) Z = L := by
  let v := push (cutWord A L R) (push Z Fin.elim0)
  have v0 : v 0 = cutWord A L R := rfl
  have v1 : v 1 = Z := rfl
  have h0 : eval (.proj 0) v = cutWord A L R := by rw [Equations.proj,v0]
  have tg := tag (.proj 0) v A L R h0
  change eval childPtr v = _
  unfold childPtr
  rw [eqIfSame _ _ _ _ _ (by rw [Equations.proj,v1,Equations.zero]),group _ _ _ _ _ tg,
    ite_eq_left (by decide : 8 ∈ [2,3,6,7,8,13,14,17,18]),fld _ _ _ _ _ _ h0]
  exact (field_cut A L R).2.1

theorem child_right (A L R : M) : at2 childPtr (cutWord A L R) O = R := by
  let v := push (cutWord A L R) (push O Fin.elim0)
  have v0 : v 0 = cutWord A L R := rfl
  have v1 : v 1 = O := rfl
  have h0 : eval (.proj 0) v = cutWord A L R := by rw [Equations.proj,v0]
  have tg := tag (.proj 0) v A L R h0
  change eval childPtr v = _
  unfold childPtr
  rw [eqIfDiff _ _ _ _ _ (by rw [Equations.proj,v1,Equations.zero]; exact Equations.nz _),
    eqIfSame _ _ _ _ _ (by rw [Equations.proj,v1,incE,Equations.zero]; rfl)]
  unfold testTag
  rw [eqIfSame _ _ _ _ _ (by rw [tg,const_model]),fld _ _ _ _ _ _ h0]
  exact (field_cut A L R).2.2

theorem context_same (A L R c : M) : at2 nextCtx (cutWord A L R) c = c := by
  let v := push (cutWord A L R) (push c Fin.elim0)
  have v0 : v 0 = cutWord A L R := rfl
  have v1 : v 1 = c := rfl
  have h0 : eval (.proj 0) v = cutWord A L R := by rw [Equations.proj,v0]
  have tg := tag (.proj 0) v A L R h0
  change eval nextCtx v = _
  unfold nextCtx
  rw [group _ _ _ _ _ tg,ite_eq_right (by decide : ¬ 8 ∈ [20,22]),Equations.proj,v1]

theorem scope_step (p c i : M) :
    at2 stateChildPR (pairN c p) i =
      cond (at2 childPtr p i) Z (S (pairN (at2 nextCtx p c) (at2 childPtr p i))) := by
  let v := push (pairN c p) (push i Fin.elim0)
  have v0 : v 0 = pairN c p := rfl
  have v1 : v 1 = i := rfl
  change eval stateChildPR v = _
  unfold stateChildPR
  simp only [chooseE,twoE,oneE,incE,pairE,Equations.zero,Equations.proj,v0,v1]
  change cond (at2 childPtr (G (pairN c p)) i) Z
    (S (pairN (at2 nextCtx (G (pairN c p)) (F (pairN c p))) (at2 childPtr (G (pairN c p)) i))) = _
  rw [fstPair,sndPair]

theorem real_children (A L R c : M) (ok : Parsed .proof (cutWord A L R)) :
    at2 stateChildPR (pairN c (cutWord A L R)) Z = S (pairN c L) ∧
    at2 stateChildPR (pairN c (cutWord A L R)) O = S (pairN c R) := by
  have x := StockModelCutSource.cut_fields A L R ok
  have l : L ≠ Z := fun h => cannot_zero (h ▸ x.2.1)
  have r : R ≠ Z := fun h => cannot_zero (h ▸ x.2.2.1)
  constructor
  · rw [scope_step,child_left,context_same,condNZ l]
  · rw [scope_step,child_right,context_same,condNZ r]

#print axioms real_children
end Aperture.PRA.StockModelCutRoutes
