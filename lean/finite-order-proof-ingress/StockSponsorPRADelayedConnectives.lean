import StockSponsorPRADelayedFormula

/-!
**Search terms** · scope rendering | actual negation conjunction implication disjunction compiler equations
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

open StockD4OldRootSigned (FmPR)
open StockD4BotRender (menu)
open StockSponsor.Static (Rep Task Calc Clause)
theorem Rep_answer_M {X A : Type} [Static.Pack A] (u : X → Nat) (g : X → A) (x : M) :
    at1 (Rep.answer u g).out.pr x = G x := by
  unfold Rep.answer; rw [Calc_snd_M,Calc_input_M]

def render (t b : M) := at1 FmPR (pairN t b)
def arrM (p q : M) := eNegM (eConjM p (eNegM q))
def disjM (p q : M) := eNegM (eConjM (eNegM p) (eNegM q))

theorem arr_rep {X : Type} {u : X → Nat} {a b : X → RichGentzen.E} (p : Rep u a) (q : Rep u b) (x : M) :
    at1 (p.E_arr q).out.pr x = arrM (at1 p.out.pr x) (at1 q.out.pr x) := by
  change at1 (p.E_conj q.E_neg).E_neg.out.pr x = _
  rw [Rep_E_neg_M,Rep_E_conj_M,Rep_E_neg_M]; rfl

theorem disj_rep {X : Type} {u : X → Nat} {a b : X → RichGentzen.E} (p : Rep u a) (q : Rep u b) (x : M) :
    at1 (p.E_disj q).out.pr x = disjM (at1 p.out.pr x) (at1 q.out.pr x) := by
  change at1 (p.E_neg.E_conj q.E_neg).E_neg.out.pr x = _
  rw [Rep_E_neg_M,Rep_E_conj_M,Rep_E_neg_M,Rep_E_neg_M]; rfl

theorem answer_right (a b : M) : at1 (Aperture.Code.right (.proj 0)) (pairN a b) = b := by
  unfold at1; rw [rightE,Equations.proj]; exact sndPair ..

theorem render_neg (x b : M) :
    render (node1M 3 x) b = eNegM (render x b) := by
  let t := node1M 3 x
  have tag := (fm_tag t b).trans (fieldM_node1_0 3 x)
  apply fm_finish
  unfold StockD4BotRender.table menu
  refine dispatch_hit_all_M (i:=3) tag rfl ?_
  refine clause_bind_all_M (Mid := fun u => u = render x b) ?_ ?_
  · refine invoke_all_M ?_ (fun u hu => hu.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node1M_ne_zero _ _) 1
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fieldM_node1_1]; rfl
  intro u hu
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,StockD4BotRender.rules,
    Static.Scope.formulas,Static.FmRec.negCase]
  simp only [Rep_E_neg_M,Rep_answer_M,hu,sndPair]

theorem render_imp (x y b : M) :
    render (node2M 4 x y) b = arrM (render x b) (render y b) := by
  let t := node2M 4 x y
  have tag := (fm_tag t b).trans (fieldM_node2_0 4 x y)
  apply fm_finish
  unfold StockD4BotRender.table menu
  refine dispatch_hit_all_M (i:=4) tag rfl ?_
  refine clause_bind_all_M (Mid := fun u => u = render x b) ?_ ?_
  · refine invoke_all_M ?_ (fun u hu => hu.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 1
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fieldM_node2_1]; rfl
  intro u hu
  refine clause_bind_all_M (Mid := fun z => z = render y b) ?_ ?_
  · refine clause_before_all_M ?_
    rw [input_fst,fstPair]
    refine invoke_all_M ?_ (fun z hz => hz.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fieldM_node2_2]; rfl
  intro z hz
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,StockD4BotRender.rules,
    Static.Scope.formulas,Static.FmRec.impCase]
  let i := one (Aperture.Code.right (.proj 0)) (Aperture.Code.left (.proj 0))
  let j := Aperture.Code.right (.proj 0)
  let v := push (pairN (pairN (pairN t b) u) z) Fin.elim0
  have v0 : v 0 = pairN (pairN (pairN t b) u) z := rfl
  change eval (pNode1 10 (pNode2 11 i (pNode1 10 j))) v = _
  simp only [pNode1E,pNode2E,i,j,oneE,leftE,rightE,answer_right,Equations.proj,v0,fstPair,sndPair,hu,hz]
  rfl

theorem render_and (x y b : M) :
    render (node2M 5 x y) b = eConjM (render x b) (render y b) := by
  let t := node2M 5 x y
  have tag := (fm_tag t b).trans (fieldM_node2_0 5 x y)
  apply fm_finish
  unfold StockD4BotRender.table menu
  refine dispatch_hit_all_M (i:=5) tag rfl ?_
  refine clause_bind_all_M (Mid := fun u => u = render x b) ?_ ?_
  · refine invoke_all_M ?_ (fun u hu => hu.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 1
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fieldM_node2_1]; rfl
  intro u hu
  refine clause_bind_all_M (Mid := fun z => z = render y b) ?_ ?_
  · refine clause_before_all_M ?_
    rw [input_fst,fstPair]
    refine invoke_all_M ?_ (fun z hz => hz.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fieldM_node2_2]; rfl
  intro z hz
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,StockD4BotRender.rules,
    Static.Scope.formulas,Static.FmRec.andCase]
  let i := one (Aperture.Code.right (.proj 0)) (Aperture.Code.left (.proj 0))
  let j := Aperture.Code.right (.proj 0)
  let v := push (pairN (pairN (pairN t b) u) z) Fin.elim0
  have v0 : v 0 = pairN (pairN (pairN t b) u) z := rfl
  change eval (pNode2 11 i j) v = _
  simp only [pNode2E,i,j,oneE,leftE,rightE,answer_right,Equations.proj,v0,fstPair,sndPair,hu,hz]
  rfl

theorem render_or (x y b : M) :
    render (node2M 6 x y) b = disjM (render x b) (render y b) := by
  let t := node2M 6 x y
  have tag := (fm_tag t b).trans (fieldM_node2_0 6 x y)
  apply fm_finish
  unfold StockD4BotRender.table menu
  refine dispatch_hit_all_M (i:=6) tag rfl ?_
  refine clause_bind_all_M (Mid := fun u => u = render x b) ?_ ?_
  · refine invoke_all_M ?_ (fun u hu => hu.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 1
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fieldM_node2_1]; rfl
  intro u hu
  refine clause_bind_all_M (Mid := fun z => z = render y b) ?_ ?_
  · refine clause_before_all_M ?_
    rw [input_fst,fstPair]
    refine invoke_all_M ?_ (fun z hz => hz.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fieldM_node2_2]; rfl
  intro z hz
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,StockD4BotRender.rules,
    Static.Scope.formulas,Static.FmRec.orCase]
  let i := one (Aperture.Code.right (.proj 0)) (Aperture.Code.left (.proj 0))
  let j := Aperture.Code.right (.proj 0)
  let v := push (pairN (pairN (pairN t b) u) z) Fin.elim0
  have v0 : v 0 = pairN (pairN (pairN t b) u) z := rfl
  change eval (pNode1 10 (pNode2 11 (pNode1 10 i) (pNode1 10 j))) v = _
  simp only [pNode1E,pNode2E,i,j,oneE,leftE,rightE,answer_right,Equations.proj,v0,fstPair,sndPair,hu,hz]
  rfl

#print axioms render_neg
#print axioms render_imp
#print axioms render_and
#print axioms render_or
end StockSponsor.PRA.Delayed
