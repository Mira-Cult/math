import ArithmeticSemantics.Diagram.SoundMaps

import ArithmeticSemantics.Diagram.Square

/-! The semantic names are levels, but the checker uses indices.
Reversing each current finite stack commutes with extension and
identifies the new name with the eigenvariable at index zero. -/
namespace Z3Source.Diagram.Ren
variable {c d : Ctx} {s t : SortTy} {x : Fm} {r q : Map} {u : Tm} {k : Nat}

def rev (c : Ctx) : Map := fun s i => c.depth s - (i+1)

theorem revGood (c : Ctx) : Sound c c (rev c) := by
  refine ⟨rfl,?_⟩
  intro s _ i h; unfold rev; omega

theorem revMoves (c : Ctx) (s : SortTy) : Same c (rev (c.push s)) (comp (bump s 0) (rev c)) := by
  intro t h i e
  by_cases a : s = t
  · subst t
    simp [rev,comp,bump,depth h,under]; omega
  · simp [rev,comp,bump,depth h,under,a,Ne.symm a]

theorem revLift (e : x.wf c = true) (s : SortTy) :
    fm (rev (c.push s)) x = (fm (rev c) x).lift s 0 := by
  rw [(revMoves c s).fmEq e,fm_comp,fm_bump]

theorem revBinder (e : x.wf (c.push s) = true) :
    fm (up (rev (c.push s)) s) x = (fm (up (rev c) s) x).lift s 1 := by
  rw [((revMoves c s).upward s).fmEq e,up_comp,up_bump,fm_comp,fm_bump]
  simp only [under,ite_true]

theorem var_lift (s t : SortTy) (k : Nat) :
    (Tm.var s k).lift t 0 = Tm.var s (under s t k) := by
  cases s with
  | nat => cases t <;> simp [Tm.var,Tm.lift,NumTm.lift,under]
  | set u =>
    by_cases g : .set u = t
    · subst t; simp [Tm.var,Tm.lift,under]
    · simp [Tm.var,Tm.lift,under,g,Ne.symm g]

theorem var_tm (s : SortTy) (r : Map) (i : Nat) :
    tm r (Tm.var s i) = Tm.var s (r s i) := by cases s <;> rfl

theorem var_ty (s : SortTy) (i : Nat) : (Tm.var s i).ty = s := by cases s <;> rfl

theorem cancelNum (x : NumTm) (k : Nat) :
    NumTm.subst k (.var k) (x.lift (k+1)) = x := by
  induction x with
  | var i =>
    simp only [NumTm.lift]
    split <;> rw [NumTm.subst]
    all_goals repeat' first | split | rfl | (congr 1 <;> omega)
  | _ => simp_all [NumTm.lift,NumTm.subst]

theorem cancelTm (x : Tm) (s : SortTy) (k : Nat) :
    Tm.subst s k (Tm.var s k) (x.lift s (k+1)) = x := by
  cases x with
  | num x =>
    cases s with
    | nat => exact congrArg Tm.num (cancelNum x _)
    | set _ => rfl
  | setVar a i =>
    by_cases h : s = .set a
    · subst s
      simp only [Tm.lift,Tm.var,true_and]
      split <;> simp only [Tm.subst,ite_true]
      all_goals repeat' first | split | rfl | (congr 1 <;> omega)
    · simp [Tm.lift,Tm.subst,h]

theorem cancel (x : Fm) (s : SortTy) (k : Nat) :
    (x.lift s (k+1)).subst s k (Tm.var s k) = x := by
  induction x generalizing k with
  | all t x p | ex t x p =>
    have a : under s t (k+1) = under s t k + 1 := by unfold under; split <;> rfl
    simp only [Fm.lift,Fm.subst,a,var_lift,p]
  | _ => simp_all [Fm.lift,Fm.subst,cancelTm]

theorem reopen (e : x.wf (c.push s) = true) (a : c.allows s = true) :
    fm (rev (c.push s)) (x.subst s 0 (Tm.var s (c.depth s))) = fm (up (rev c) s) x := by
  rw [subst0 _ (var_ty s _),revBinder e,var_tm]
  have i : rev (c.push s) s (c.depth s) = 0 := by simp [rev,depth a,under]
  rw [i]
  exact cancel _ _ 0

theorem revEmpty (e : x.wf (Ctx.empty k) = true) : fm (rev (Ctx.empty k)) x = x := by
  have a : Same (Ctx.empty k) (rev (Ctx.empty k)) idMap := by
    intro t _ i hi
    simp [Ctx.empty,Ctx.depth,List.getD_eq_getElem?_getD,List.getElem?_replicate] at hi
    split at hi <;> simp at hi
  rw [a.fmEq e,id_fm]

end Z3Source.Diagram.Ren

