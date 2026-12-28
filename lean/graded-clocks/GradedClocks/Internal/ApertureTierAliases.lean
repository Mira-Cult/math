import GradedClocks.Internal.ApertureTierIndexed

/-! Type and operational semantics commute with simultaneous set-name
renaming, including under different lower binders. -/
namespace Aperture.Tier.Source
open Z3Source

def Over (r : Rename) : SortTy → Rename
  | .nat => r
  | .set t => lift r t.level

def entry (r : Rename) : Tm → Tm
  | .num n => .num n
  | .setVar t i => .setVar t (r t.level i)

def act (r : Rename) : Fm → Fm
  | .bot => .bot
  | .eq t x y => .eq t (entry r x) (entry r y)
  | .mem t x y => .mem t (entry r x) (entry r y)
  | .neg a => .neg (act r a)
  | .imp a b => .imp (act r a) (act r b)
  | .and a b => .and (act r a) (act r b)
  | .or a b => .or (act r a) (act r b)
  | .all t a => .all t (act (Over r t) a)
  | .ex t a => .ex t (act (Over r t) a)

theorem eqVia (r : Rename) (s x y) :
    eqTy s (entry r x) (entry r y) = rename r (eqTy s x y) := by
  cases s <;> cases x <;> cases y <;> try rfl
  simp only [entry,eqTy]
  split
  · next h => obtain ⟨rfl,rfl⟩ := h; exact ((natural _).eq r _ _).symm
  · rfl

theorem memVia (r : Rename) (s x y) :
    memTy s (entry r x) (entry r y) = rename r (memTy s x y) := by
  cases s <;> cases x <;> cases y <;> try rfl
  · simp only [entry,memTy]
    split
    · next h => cases h; rfl
    · rfl
  · simp only [entry,memTy]
    split
    · next h => obtain ⟨rfl,rfl⟩ := h; exact (pointRename r _ _ _).symm
    · rfl

theorem allVia (r : Rename) (s a) :
    rename r (universalT s a) = universalT s (rename (Over r s) a) := by
  cases s
  · rfl
  · exact (natural _).each _ _

theorem coded (r : Rename) (a : Fm) : ty (act r a) = rename r (ty a) := by
  induction a generalizing r with
  | bot => rfl
  | mem => exact memVia _ _ _ _
  | eq => exact eqVia _ _ _ _
  | neg _ ih => simp only [act,ty,ih]; rfl
  | imp _ _ l q | and _ _ l q | or _ _ l q => simp only [act,ty,l,q]; rfl
  | all _ _ ih => rw [act,ty,ty,ih,allVia]
  | ex _ _ ih => simp only [act,ty,ih,existentialT,fn,rename,allVia]

def pull (r : Rename) (v : Assignment) : Assignment :=
  {v with sets := fun k i => v.sets k (r k i)}

theorem pullSet (r : Rename) (v : Assignment) (j : Nat) (X : Family j) :
    pull (lift r j) (v.set j X) = (pull r v).set j X := by
  unfold Assignment.set pull
  congr 1
  funext k i
  by_cases e : j = k
  · subst k; cases i <;> simp [lift,up,Aperture.Pure.extend]
  · simp [lift,e]

open Descent

theorem eqMoved (g : Stream) (R : PRel) (v : Assignment) (r : Rename) (s x y) :
    eqSem g R v s (entry r x) (entry r y) = eqSem g R (pull r v) s x y := by
  cases s <;> cases x <;> cases y <;> try rfl
  simp only [entry,eqSem]
  split
  · next h => obtain ⟨rfl,rfl⟩ := h; rfl
  · rfl

theorem memMoved (R : PRel) (v : Assignment) (r : Rename) (s x y) :
    memSem R v s (entry r x) (entry r y) = memSem R (pull r v) s x y := by
  cases s <;> cases x <;> cases y <;> try rfl
  · simp only [entry,memSem]
    split
    · next h => cases h; rfl
    · rfl
  · simp only [entry,memSem]
    split
    · next h => obtain ⟨rfl,rfl⟩ := h; rfl
    · rfl

theorem boundVia (g : Stream) (R : PRel) (v : Assignment) (r : Rename) (s : SortTy)
    (P Q : Assignment → PRel) (h : ∀ w, P w = Q (pull (Over r s) w)) :
    universal g R v s P = universal g R (pull r v) s Q := by
  cases s with
  | nat =>
    apply congrArg (All g); funext n; exact h _
  | set t =>
    apply congrArg (Every g R t.level); funext X
    rw [h,Over,pullSet]

theorem meaning (g : Stream) (R : PRel) (v : Assignment) (r : Rename) (a : Fm) :
    sem g R (act r a) v = sem g R a (pull r v) := by
  induction a generalizing r v with
  | bot => rfl
  | mem => exact memMoved _ _ _ _ _ _
  | eq => exact eqMoved _ _ _ _ _ _ _
  | neg _ ih => simp only [act,sem,ih]
  | imp _ _ l q | and _ _ l q | or _ _ l q => simp only [act,sem,l,q]
  | all t _ ih => exact boundVia _ _ _ _ _ _ _ (fun w => ih w _)
  | ex t _ ih =>
    rw [act,sem,sem,existential,existential]
    apply congrArg (fun x => Arr g x R)
    exact boundVia _ _ _ _ _ _ _ (fun w => by rw [ih])


theorem sameLevel (s t : SortTy) : s.level = t.level ↔ s = t := by
  refine ⟨?_,fun h => congrArg _ h⟩
  induction s generalizing t with
  | nat =>
    cases t with
    | nat => exact fun _ => rfl
    | set t => intro h; exact False.elim (Nat.succ_ne_zero _ h.symm)
  | set s ih =>
    cases t with
    | nat => intro h; exact False.elim (Nat.succ_ne_zero _ h)
    | set t => intro h; exact congrArg SortTy.set (ih t (Nat.succ.inj h))

theorem advance (s t : SortTy) (i : Nat) :
    Tm.lift t 0 (.setVar s i) = .setVar s (Z3Source.under (.set s) t i) := by
  by_cases e : t = .set s
  · subst t; simp [Tm.lift,Z3Source.under]
  · simp [Tm.lift,Z3Source.under,e,Ne.symm e]

theorem cover (s t : SortTy) (c i : Nat) :
    Over (Alias.replace s.level c i) t =
      Alias.replace s.level (Z3Source.under (.set s) t c) (Z3Source.under (.set s) t i) := by
  cases t with
  | nat => rfl
  | set t => simp [Over,Alias.pushed,raised,Z3Source.under,sameLevel]

theorem named (s : SortTy) (c i : Nat) (x : Tm) :
    Tm.subst (.set s) c (.setVar s i) x = entry (Alias.replace s.level c i) x := by
  cases x with
  | num => rfl
  | setVar t l =>
    by_cases e : s = t
    · subst t
      by_cases q : l = c
      · subst l; simp [Tm.subst,entry,Alias.replace]
      · simp [Tm.subst,entry,Alias.replace,lower,q,Ne.symm q]
        split <;> rfl
    · simp [Tm.subst,entry,Alias.replace,sameLevel,e]

theorem plugged (s : SortTy) (a : Fm) (c i : Nat) :
    Fm.subst (.set s) c (.setVar s i) a = act (Alias.replace s.level c i) a := by
  induction a generalizing c i with
  | bot => rfl
  | mem | eq => simp only [Fm.subst,act,named]
  | neg _ ih => rw [Fm.subst,act,ih]
  | imp _ _ l r | and _ _ l r | or _ _ l r => simp only [Fm.subst,act,l,r]
  | all _ _ ih | ex _ _ ih => simp only [Fm.subst,act,advance,ih,cover]

theorem lifted (s : SortTy) (a : Fm) (c : Nat) :
    a.lift (.set s) c = act (Alias.gap s.level c) a := by
  have cell (x : Tm) (n : Nat) : x.lift (.set s) n = entry (Alias.gap s.level n) x := by
    cases x with
    | num => rfl
    | setVar t l =>
      simp only [Tm.lift,entry,Alias.gap,sameLevel,SortTy.set.injEq]
      split <;> rfl
  have up (t : SortTy) (n : Nat) :
      Over (Alias.gap s.level n) t = Alias.gap s.level (Z3Source.under (.set s) t n) := by
    cases t with
    | nat => rfl
    | set t => simp [Over,Alias.gapLift,raised,Z3Source.under,sameLevel]
  induction a generalizing c with
  | bot => rfl
  | mem | eq => simp only [Fm.lift,act,cell]
  | neg _ ih => rw [Fm.lift,act,ih]
  | imp _ _ l r | and _ _ l r | or _ _ l r => simp only [Fm.lift,act,l,r]
  | all _ _ ih | ex _ _ ih => simp only [Fm.lift,act,ih,up]

theorem pulled (v : Assignment) (j i : Nat) :
    pull (Alias.replace j 0 i) v = v.set j (v.sets j i) := by
  unfold pull Assignment.set
  congr 1
  funext k n
  by_cases e : j = k
  · subst k; cases n <;> simp only [Alias.replace,lower,Aperture.Pure.extend,dite_true,ite_true,Nat.zero_ne_add_one,ite_false,Nat.zero_lt_succ,Nat.succ_sub_one]
  · simp [Alias.replace,e]

theorem unchanged (v : Assignment) (j : Nat) (X : Family j) :
    pull (bump j) (v.set j X) = v := by
  unfold pull Assignment.set
  congr 1
  funext k n
  by_cases e : j = k
  · subst k; simp [bump,Aperture.Pure.extend]
  · simp [bump,e]

theorem atName (s : SortTy) (a : Fm) (c i : Nat) :
    ty (Fm.subst (.set s) c (.setVar s i) a) =
      inst s.level c (Alias.long s.level i) (ty a) := by
  rw [plugged,coded,Alias.resolved s.level]

theorem atValue (g : Stream) (R : PRel) (v : Assignment) (s : SortTy) (a : Fm) (i : Nat) :
    sem g R (Fm.subst (.set s) 0 (.setVar s i) a) v =
      sem g R a (v.set s.level (v.sets s.level i)) := by
  rw [plugged,meaning,pulled]

theorem liftTy (s : SortTy) (a : Fm) :
    ty (a.lift (.set s) 0) = rename (bump s.level) (ty a) := by
  rw [lifted,coded,Alias.gapZero]

theorem liftSem (g : Stream) (R : PRel) (v : Assignment) (s : SortTy) (a : Fm)
    (X : Family s.level) : sem g R (a.lift (.set s) 0) (v.set s.level X) = sem g R a v := by
  rw [lifted,meaning,Alias.gapZero,unchanged]

end Aperture.Tier.Source
