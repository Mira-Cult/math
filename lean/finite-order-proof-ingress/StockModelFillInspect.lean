import StockModelFillUse

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelFillInspect
open Bridge Code
open StockModelFillUse (e rawW rawR rawD tick_at rawW_at rawR_at rawD_at)
open StockStackGo (lit_eq)
open StockStackScore (work withTwo withOne single node2_model node3_model forkMassTail)
open StockWordFields (field_model match_model push_model const_model tail_model)
open StockRawFrameGo (attach)
open StockRawAppend (app_zero app_cons value_model)
open StockRawFrameRun (meter fill_framed)
open StockSponsor.Number (tick fillPR)
open StockFillFrozen (exact_at)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockWorkWeight (twice twiceS twice_add twice_mono)
variable {M : Type} [Ops M] [Model M]

def withThree (i : Nat) (x y z : M) : M := consN (lit i) (consN x (consN y (consN z Z)))

def initArgs (p g : M) := e (StockFillFrozen.start p g)

theorem raw_job (p g : M) :
    at1 tick (StockFillFrozen.start p g) =
      eval (StockSponsor.Number.go (field rawW 1) (field rawW 2) rawR rawD) (initArgs p g) := by
  unfold initArgs StockFillFrozen.start
  rw [tick_at,StockSponsor.Number.act,match_model,rawW_at]
  have f : StockWordFields.nth (work p g) 0 = (lit 0 : M) := by
    simp [work,withTwo,StockWordFields.nth,StockWordFields.tailN,headCons]
  rw [f,ite_eq_left rfl]

theorem init_plan (p g : M) : eval (field rawW 1) (initArgs p g) = p := by
  unfold initArgs StockFillFrozen.start
  simp [field_model,rawW_at,work,withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem init_env (p g : M) : eval (field rawW 2) (initArgs p g) = g := by
  unfold initArgs StockFillFrozen.start
  simp [field_model,rawW_at,work,withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem plan_nth (p g : M) : StockWordFields.nth (eval rawW (initArgs p g)) 1 = p := by
  rw [← field_model]
  exact init_plan p g

theorem env_nth (p g : M) : StockWordFields.nth (eval rawW (initArgs p g)) 2 = g := by
  rw [← field_model]
  exact init_env p g

theorem init_work (p g : M) : eval rawR (initArgs p g) = Z := rawR_at _ _ _
theorem init_data (p g : M) : eval rawD (initArgs p g) = Z := rawD_at _ _ _

theorem slot_tick (i g : M) :
    at1 tick (StockFillFrozen.start (withOne 0 i) g) =
      pairN Z (consN (head (run tailPR i g)) Z) := by
  rw [raw_job]
  unfold StockSponsor.Number.go
  rw [match_model,init_plan]
  have h : StockWordFields.nth (withOne 0 i) 0 = (lit 0 : M) := by
    simp [withOne,StockWordFields.nth,StockWordFields.tailN,headCons]
  rw [h,ite_eq_left rfl,pairE,push_model,value_model,field_model,init_plan,init_env,init_work,init_data]
  have f : StockWordFields.nth (withOne 0 i) 1 = i := by
    simp [withOne,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  rw [f]

theorem fill_slot (i g : M) :
    at2 fillPR (withOne 0 i) g = head (run tailPR i g) := by
  let p := withOne 0 i
  have e : run tick O (StockFillFrozen.start p g) = pairN Z (consN (head (run tailPR i g)) Z) := by
    rw [O,runS,runZ]
    exact slot_tick _ _
  have l : O ≤ₚ p := by change S Z ≤ₚ consN _ _; exact leSucc (leZ _)
  rw [exact_at _ _ _ _ e (leTrans l (leParts _ _)),headCons]

theorem binary_run (p a b g asm : M) (wrap : M → M → M)
    (na : a ≠ Z) (nb : b ≠ Z)
    (issued : at1 tick (StockFillFrozen.start p g) =
      pairN (consN (work a g) (consN (work b g) (consN asm Z))) Z)
    (link : ∀ l r, at1 tick (pairN (consN asm Z) (consN r (consN l Z))) =
      pairN Z (consN (wrap l r) Z))
    (bound : ∀ i j, i ≤ₚ twice a → j ≤ₚ twice b → S (S (i ⊕ₚ j)) ≤ₚ twice p) :
    at2 fillPR p g = wrap (at2 fillPR a g) (at2 fillPR b g) := by
  let i := G (meter (StockFillFrozen.start a g) (a ⊕ₚ a))
  let j := G (meter (StockFillFrozen.start b g) (b ⊕ₚ b))
  let A := at2 fillPR a g
  let B := at2 fillPR b g
  let r : M := consN asm Z
  have x := fill_framed a g (consN (work b g) r) Z na
  have y := fill_framed b g r (consN A Z) nb
  have a0 : attach (StockFillFrozen.start a g) (consN (work b g) r) Z =
      pairN (consN (work a g) (consN (work b g) r)) Z := by
    rw [attach,StockFillFrozen.start,fstPair,sndPair,app_cons,app_zero,app_zero]
  have b0 : attach (StockFillFrozen.start b g) r (consN A Z) =
      pairN (consN (work b g) r) (consN A Z) := by
    rw [attach,StockFillFrozen.start,fstPair,sndPair,app_cons,app_zero,app_zero]
  have ax := x.2
  have bys := y.2
  rw [a0] at ax
  rw [b0] at bys
  have e : run tick (S (S (i ⊕ₚ j))) (StockFillFrozen.start p g) =
      pairN Z (consN (wrap A B) Z) := by
    rw [runS,show S (i ⊕ₚ j) = O ⊕ₚ (i ⊕ₚ j) from (by rw [O,addSucc,addZero]),
      runPlus,runPlus,O,runS,runZ,issued]
    change at1 tick (run tick j (run tick i (pairN (consN (work a g) (consN (work b g) r)) Z))) = _
    rw [ax,bys]
    exact link _ _
  rw [exact_at p g _ _ e (bound i j x.1 y.1),headCons]

theorem both_tick (s a b g : M) :
    at1 tick (StockFillFrozen.start (withThree 8 s a b) g) =
      pairN (consN (work a g) (consN (work b g) (consN (withOne 5 s) Z))) Z := by
  rw [raw_job]
  unfold StockSponsor.Number.go
  have h : StockWordFields.nth (withThree 8 s a b) 0 = (lit 8 : M) := by
    simp [withThree,StockWordFields.nth,StockWordFields.tailN,headCons]
  simp only [match_model,init_plan,h,lit_eq,ite_true]
  rw [ite_eq_right (by decide : ¬ ((8 : Nat) = 0))]
  rw [ite_eq_right (by decide : ¬ ((8 : Nat) = 1))]
  rw [ite_eq_right (by decide : ¬ ((8 : Nat) = 2))]
  rw [ite_eq_right (by decide : ¬ ((8 : Nat) = 3))]
  rw [ite_eq_right (by decide : ¬ ((8 : Nat) = 4))]
  rw [ite_eq_right (by decide : ¬ ((8 : Nat) = 5))]
  rw [ite_eq_right (by decide : ¬ ((8 : Nat) = 6))]
  rw [ite_eq_right (by decide : ¬ ((8 : Nat) = 7))]
  simp only [pairE,push_model,node2_model,StockStackGo.unary_model,field_model,init_work,init_data]
  rw [plan_nth,env_nth]
  simp only [withThree,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  rfl

theorem both_assembly (s x y : M) :
    at1 tick (pairN (consN (withOne 5 s) Z) (consN y (consN x Z))) =
      pairN Z (consN (withThree 2 s x y) Z) := by
  rw [tick_at]
  let d := consN y (consN x Z)
  let v := e (pairN (consN (withOne 5 s) Z) d)
  change eval (StockSponsor.Number.act rawW rawR rawD) v = _
  have h : StockWordFields.nth (eval rawW v) 0 = (lit 5 : M) := by
    unfold v
    rw [rawW_at]
    simp [withOne,StockWordFields.nth,StockWordFields.tailN,headCons]
  unfold StockSponsor.Number.act
  simp only [match_model,h,lit_eq,ite_true]
  rw [ite_eq_right (by decide : ¬ ((5 : Nat) = 0))]
  rw [ite_eq_right (by decide : ¬ ((5 : Nat) = 1))]
  rw [ite_eq_right (by decide : ¬ ((5 : Nat) = 2))]
  rw [ite_eq_right (by decide : ¬ ((5 : Nat) = 3))]
  rw [ite_eq_right (by decide : ¬ ((5 : Nat) = 4))]
  unfold v d
  simp only [pairE,push_model,node3_model,field_model,rawR_at,rawD_at,rawW_at,oneE,tail_model,
    tailCons,StockWordFields.nth,StockWordFields.tailN,headCons,withOne,withThree]

theorem fill_both (s a b g : M) (na : a ≠ Z) (nb : b ≠ Z) :
    at2 fillPR (withThree 8 s a b) g =
      withThree 2 s (at2 fillPR a g) (at2 fillPR b g) := by
  apply binary_run _ a b _ (withOne 5 s) (withThree 2 s) na nb (both_tick s a b g) (both_assembly s)
  intro i j hi hj
  have both : i ⊕ₚ j ≤ₚ twice (a ⊕ₚ b) := by
    rw [← twice_add]
    exact leTrans (leAddRight hi _) (leAddLeft _ hj)
  have tag : StockWordFields.nth (withThree 8 s a b) 0 = (lit (6+2) : M) := by
    simp [withThree,StockWordFields.nth,StockWordFields.tailN,headCons]
  have gap := forkMassTail (withThree 8 s a b) 6 tag
  have l : StockWordFields.nth (withThree 8 s a b) 2 = a := by
    simp [withThree,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  have r : StockWordFields.nth (withThree 8 s a b) 3 = b := by
    simp [withThree,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  rw [l,r] at gap
  have q := twice_mono gap
  rw [twiceS,twiceS] at q
  exact leTrans (leSucc (leSucc both)) (leTrans (leStep _) (leTrans (leStep _) q))

theorem split_tick (p x y g : M) :
    at1 tick (StockFillFrozen.start (withOne 12 p) (consN (withTwo 1 x y) g)) =
      StockFillFrozen.start p (consN x (consN y g)) := by
  rw [raw_job]
  unfold StockSponsor.Number.go
  have h : StockWordFields.nth (withOne 12 p) 0 = (lit 12 : M) := by
    simp [withOne,StockWordFields.nth,StockWordFields.tailN,headCons]
  simp only [match_model,init_plan,h,lit_eq]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 0))]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 1))]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 2))]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 3))]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 4))]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 5))]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 6))]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 7))]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 8))]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 9))]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 10))]
  rw [ite_eq_right (by decide : ¬ ((12 : Nat) = 11))]
  have c : StockWordFields.nth
      (eval (field (field rawW 2) 0) (initArgs (withOne 12 p) (consN (withTwo 1 x y) g))) 0 =
        (lit 1 : M) := by
    rw [field_model,init_env]
    simp [withTwo,StockWordFields.nth,StockWordFields.tailN,headCons]
  rw [ite_eq_left c]
  simp only [pairE,push_model,node2_model,field_model,oneE,tail_model,init_work,init_data]
  rw [plan_nth,env_nth]
  simp only [withOne,withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  rfl

theorem fill_split (p x y g : M) (nz : p ≠ Z) :
    at2 fillPR (withOne 12 p) (consN (withTwo 1 x y) g) = at2 fillPR p (consN x (consN y g)) := by
  let t := consN x (consN y g)
  let n := twice p
  let w := withOne 12 p
  have f := StockStackShape.fill_singleton p t nz
  have u : run tick (S n) (StockFillFrozen.start w (consN (withTwo 1 x y) g)) =
      pairN Z (consN (at2 fillPR p t) Z) := by
    have e : O ⊕ₚ n = S n := by rw [O,addSucc,addZero]
    rw [← e,runPlus,O,runS,runZ,split_tick]
    exact f
  have low : S p ≤ₚ w := by
    have q : S p ≤ₚ consN p Z := leSucc (leTrans (leParts p _) (StockPairRaw.pair_large p _))
    exact leTrans q (leTrans (leStep _) (consGrows _ _))
  have cap : S n ≤ₚ twice w := by
    have h := twice_mono low
    rw [twiceS] at h
    exact leTrans (leStep _) h
  rw [exact_at _ _ _ _ u cap,headCons]

#print axioms fill_slot
#print axioms fill_both
#print axioms fill_split
end Aperture.PRA.StockModelFillInspect
