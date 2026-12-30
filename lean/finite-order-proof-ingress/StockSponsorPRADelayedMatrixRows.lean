import StockSponsorPRADelayedMatrixLowMem
/-!
**Search terms** · EqSubst | matrix atomic dispatch | numeral sort | set index
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open Static (Task Clause Calc Rep)
open Static.Matrix (View tyRules indexRules)
open Numeric
open StockIndexedSourcePRScope (natPR)
open StockModelSourceGrammar (Parsed)
open Z3Source (SortTy Tm NumTm)
open RichGentzen (Br E Tree)
open Linked (bit_eval digit)
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {s t : X → SortTy} {tm tm' : X → Tm} {v : X → View}
variable {r : X → Br} {a b : X → E}
attribute [local instance] Classical.propDecidable

theorem finish_check (t v C : M) (loc : BranchAllM table (pairN t (pairN v C))
    (fun a => F a <ₚ t) (fun a ans => ans = at1 buildPR a) (fun out => treeCheckM out C = O)) :
    treeCheckM (build t v C) C = O := by
  obtain ⟨out,ok,hM⟩ := loc.toLocalM (at1 buildPR) (fun _ _ => rfl)
  suffices e : at1 buildPR (pairN t (pairN v C)) = out by unfold build; rw [e]; exact ok
  rw [value]
  refine (clause_unfold_M (Nat.le_refl _) (hM.weaken (fun a ans ⟨hlt,heq⟩ => ?_) (Nat.le_refl _))).2
  refine ⟨by rw [fm_rank,fm_rank,fstPair]; exact hlt,?_,(heq.trans (value _)).symm⟩
  rw [← StockPairRaw.pair_eta a]
  exact total _ _

variable {R : M → M → M → M → Prop}

def HighEq (R : M → M → M → M → Prop) :=
  ∀ {X : Type} {u : X → Nat} {v : X → View} {s : X → SortTy} {tm tm' : X → Tm} {r : X → Br}
    (p : Rep u v) (g : Rep u s) (h : Rep u tm) (j : Rep u tm')
    (q : Rep u r) (z : M), F (at1 p.out.pr z) ≠ Z → Clean (at1 p.out.pr z) →
    let v := at1 p.out.pr z
    let C := at1 q.out.pr z
    let s := at1 g.out.pr z
    let x := at1 h.out.pr z
    let y := at1 j.out.pr z
    Parsed .term x → Parsed .term y → Input R v C s x → Input R v C s y →
    Own (node3M 1 s x y) v C → treeCheckM (at1 (p.Matrix_eq g h j q).out.pr z) C = O

theorem eq_row (high : HighEq R) (p : Rep u v) (g : Rep u s) (h : Rep u tm) (j : Rep u tm')
    (q : Rep u r) (z : M) (D : M) (e : at1 q.out.pr z = D) :
    let v := at1 p.out.pr z
    let s := at1 g.out.pr z
    let x := at1 h.out.pr z
    let y := at1 j.out.pr z
    let w := job (node3M 1 s x y) v D
    Parsed .term x → Parsed .term y → (Scopes w ∧ Ready Low w ∧ Ready R w) →
    Own (node3M 1 s x y) v D → treeCheckM (at1 (p.Matrix_eq g h j q).out.pr z) D = O := by
  subst D
  intro v s x y w px py inv own
  have clean := (clean_job ..).mp inv.1
  by_cases mode : F v = Z
  · obtain ⟨hx,hy⟩ := equality_inputs ((ready_job ..).mp inv.2.1)
    exact low_equality p g h j q z mode clean px py hx hy own
  obtain ⟨hx,hy⟩ := equality_inputs ((ready_job ..).mp inv.2.2)
  exact high p g h j q z mode clean px py hx hy own

theorem eq_atom (high : HighEq R) : Atomic (fun w => Scopes w ∧ Ready Low w ∧ Ready R w) 1 := by
  intro s a b v C pa pb _ inv own
  apply finish_check
  unfold table menu
  refine dispatch_hit_all_M (i:=1) ((fm_tag (node3M 1 s a b) (pairN v C)).trans (fieldM_node3_0 ..))
    rfl (pure_all_M ?_)
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,Static.Matrix.rules,Static.FmRec.eqCase]
  refine eq_row high _ _ _ _ _ _ C ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,
      fieldM_node3_1,fieldM_node3_2,fieldM_node3_3] <;> assumption

def HighMem (R : M → M → M → M → Prop) :=
  ∀ {X : Type} {u : X → Nat} {v : X → View} {s : X → SortTy} {tm tm' : X → Tm} {r : X → Br}
    (p : Rep u v) (g : Rep u s) (h : Rep u tm) (j : Rep u tm')
    (q : Rep u r) (z : M), F (at1 p.out.pr z) ≠ Z → Clean (at1 p.out.pr z) →
    let v := at1 p.out.pr z
    let C := at1 q.out.pr z
    let s := at1 g.out.pr z
    let x := at1 h.out.pr z
    let y := at1 j.out.pr z
    Parsed .term x → Parsed .term y → Input R v C s x → Input R v C (S s) y →
    Own (node3M 2 s x y) v C → treeCheckM (at1 (p.Matrix_mem g h j q).out.pr z) C = O

theorem mem_row (high : HighMem R) (p : Rep u v) (g : Rep u s) (h : Rep u tm) (j : Rep u tm')
    (q : Rep u r) (z : M) (D : M) (e : at1 q.out.pr z = D) :
    let v := at1 p.out.pr z
    let s := at1 g.out.pr z
    let x := at1 h.out.pr z
    let y := at1 j.out.pr z
    let w := job (node3M 2 s x y) v D
    Parsed .term x → Parsed .term y → (Scopes w ∧ Ready Low w ∧ Ready R w) →
    Own (node3M 2 s x y) v D → treeCheckM (at1 (p.Matrix_mem g h j q).out.pr z) D = O := by
  subst D
  intro v s x y w px py inv own
  have clean := (clean_job ..).mp inv.1
  by_cases mode : F v = Z
  · obtain ⟨hx,hy⟩ := member_inputs ((ready_job ..).mp inv.2.1)
    exact low_membership p g h j q z mode clean px py hx hy own
  obtain ⟨hx,hy⟩ := member_inputs ((ready_job ..).mp inv.2.2)
  exact high p g h j q z mode clean px py hx hy own

theorem mem_atom (high : HighMem R) : Atomic (fun w => Scopes w ∧ Ready Low w ∧ Ready R w) 2 := by
  intro s a b v C pa pb _ inv own
  apply finish_check
  unfold table menu
  refine dispatch_hit_all_M (i:=2) ((fm_tag (node3M 2 s a b) (pairN v C)).trans (fieldM_node3_0 ..))
    rfl (pure_all_M ?_)
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,Static.Matrix.rules,Static.FmRec.memCase]
  refine mem_row high _ _ _ _ _ _ C ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,
      fieldM_node3_1,fieldM_node3_2,fieldM_node3_3] <;> assumption

theorem subst_after_low (h : Inventory R) (e : HighEq R) (m : HighMem R) :
    TreeSound (M:=M) 27 Static.Provider.make4.out.pr :=
  (low_inventory.preserved.both h.preserved).check (eq_atom e) (mem_atom m)

#print axioms subst_after_low
end StockSponsor.PRA.Delayed.Covariance
