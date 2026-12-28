import GradedClocks.Internal.ApertureTierFrame

/-! Numerical lift and substitution commute with graded set binders. -/
namespace Aperture.Tier.Source.Num
open Z3Source Descent
open Aperture.Pure (extend)

def skip (k : Nat) (v : Assignment) : Assignment :=
  {v with nums := fun i => if k ≤ i then v.nums (i+1) else v.nums i}
def insert (k : Nat) (u : NumTm) (v : Assignment) : Assignment :=
  {v with nums := fun i => if i = k then num v.nums u else
    if k < i then v.nums (i-1) else v.nums i}

theorem eqNums {v w : Assignment} (e : ∀ i, v.nums i = w.nums i) (r : v.sets = w.sets) : v = w := by
  have h := funext e
  cases v; cases w; cases r; cases h; rfl

theorem skipNext (k) (v : Assignment) (x) : skip (k+1) (v.num x) = (skip k v).num x := by
  refine eqNums ?_ rfl
  intro i
  cases i <;> simp [skip,Assignment.num,extend]

theorem liftNum (u : NumTm) (v : Nat → Nat) (x : Nat) :
    num (extend x v) (u.lift 0) = num v u := by
  induction u <;> simp_all [num,NumTm.lift,extend]

theorem insertNext (k u) (v : Assignment) (x) :
    insert (k+1) (u.lift 0) (v.num x) = (insert k u v).num x := by
  refine eqNums ?_ rfl
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [insert,Assignment.num,Nat.succ.injEq,Nat.succ_lt_succ_iff,liftNum]
    cases i <;> simp [extend]

theorem skipZero (v : Assignment) (x) : skip 0 (v.num x) = v := by
  exact eqNums (fun _ => rfl) rfl

theorem insertZero (t) (v : Assignment) :
    insert 0 t v = v.num (num v.nums t) := by
  refine eqNums ?_ rfl
  intro i
  cases i <;> rfl

theorem numLift (k) (v : Assignment) (t : NumTm) :
    num v.nums (t.lift k) = num (skip k v).nums t := by
  induction t <;> simp_all [NumTm.lift,num]
  rename_i i
  by_cases h : k ≤ i <;> simp only [h,skip,↓reduceIte,num]

theorem numSub (k u) (v : Assignment) (t : NumTm) :
    num v.nums (NumTm.subst k u t) = num (insert k u v).nums t := by
  induction t <;> simp_all [NumTm.subst,num]
  rename_i i
  by_cases h : i = k <;> by_cases e : k < i <;> simp only [h,e,insert,↓reduceIte,num]

theorem tyLift (k) (a : Fm) : ty (a.lift .nat k) = ty a := by
  induction a generalizing k with
  | bot => rfl
  | eq s x y | mem s x y => cases x <;> cases y <;> cases s <;>
    simp [Fm.lift,ty,Tm.lift,eqTy,memTy] <;> rfl
  | neg a ih => rw [Fm.lift,ty,ty,ih]
  | imp a b ih jh | and a b ih jh | or a b ih jh => rw [Fm.lift,ty,ty,ih,jh]
  | all s a ih | ex s a ih => cases s <;> rw [Fm.lift,ty,ty,ih]

theorem semLift (k) (v : Assignment) (g R) (a : Fm) :
    sem g R (a.lift .nat k) v = sem g R a (skip k v) := by
  induction a generalizing k v with
  | bot => rfl
  | eq s x y | mem s x y =>
    cases x <;> cases y <;> cases s <;> simp [Fm.lift,sem,Tm.lift,eqSem,memSem,numLift] <;> rfl
  | neg a ih => rw [Fm.lift,sem,sem,ih]
  | imp a b ih jh | and a b ih jh | or a b ih jh => rw [Fm.lift,sem,sem,ih,jh]
  | all s a ih | ex s a ih =>
    match s with
    | .nat =>
      first
      | apply congrArg (All g)
      | apply congrArg (fun F : Nat → PRel => Arr g (All g (fun i => Arr g (F i) R)) R)
      funext i
      exact (ih (k+1) (v.num i)).trans (congrArg (sem g R a) (skipNext k v i))
    | .set t =>
      first
      | apply congrArg (Every g R t.level)
      | apply congrArg (fun F : Family t.level → PRel =>
          Arr g (Every g R t.level (fun X => Arr g (F X) R)) R)
      funext X
      exact ih k (v.set t.level X)

theorem tySub (k u) (a : Fm) : ty (a.subst .nat k (.num u)) = ty a := by
  induction a generalizing k u with
  | bot => rfl
  | eq s x y | mem s x y => cases x <;> cases y <;> cases s <;>
    simp [Fm.subst,ty,Tm.subst,eqTy,memTy] <;> rfl
  | neg a ih => rw [Fm.subst,ty,ty,ih]
  | imp a b ih jh | and a b ih jh | or a b ih jh => rw [Fm.subst,ty,ty,ih,jh]
  | all s a ih | ex s a ih => cases s <;> rw [Fm.subst,Tm.lift,ty,ty,ih]

theorem semSub (k u) (v : Assignment) (g R) (a : Fm) :
    sem g R (a.subst .nat k (.num u)) v = sem g R a (insert k u v) := by
  induction a generalizing k u v with
  | bot => rfl
  | eq s x y | mem s x y =>
    cases x <;> cases y <;> cases s <;> simp [Fm.subst,sem,Tm.subst,eqSem,memSem,numSub] <;> rfl
  | neg a ih => rw [Fm.subst,sem,sem,ih]
  | imp a b ih jh | and a b ih jh | or a b ih jh => rw [Fm.subst,sem,sem,ih,jh]
  | all s a ih | ex s a ih =>
    match s with
    | .nat =>
      first
      | apply congrArg (All g)
      | apply congrArg (fun F : Nat → PRel => Arr g (All g (fun i => Arr g (F i) R)) R)
      funext i
      exact (ih (k+1) (u.lift 0) (v.num i)).trans (congrArg (sem g R a) (insertNext k u v i))
    | .set t =>
      first
      | apply congrArg (Every g R t.level)
      | apply congrArg (fun F : Family t.level → PRel =>
          Arr g (Every g R t.level (fun X => Arr g (F X) R)) R)
      funext X
      exact ih k u (v.set t.level X)


theorem semAt (t : NumTm) (v : Assignment) (g R) (a : Fm) :
    sem g R (a.subst .nat 0 (.num t)) v = sem g R a (v.num (num v.nums t)) := by
  rw [semSub,insertZero]

theorem tyNext (a : Fm) : ty a.substSucc = ty a := by
  rw [Fm.substSucc,tySub,tyLift]

theorem semNext (v : Assignment) (g R) (a : Fm) (i : Nat) :
    sem g R a.substSucc (v.num i) = sem g R a (v.num (i+1)) := by
  rw [Fm.substSucc,semAt,semLift,skipNext,skipZero]
  rfl

end Aperture.Tier.Source.Num
