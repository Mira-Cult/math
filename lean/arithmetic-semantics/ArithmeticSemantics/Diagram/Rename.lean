import ArithmeticSemantics.Diagram.Scope

/-! Renamings commute with the *stock* binder, lift and substitution
operations. Each sort has its own independent variable stack. -/
namespace Z3Source.Diagram.Ren
abbrev Map := SortTy → Nat → Nat

def raised (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => r n + 1

def up (r : Map) (s : SortTy) : Map :=
  fun t => if s = t then raised (r t) else r t

def bump (s : SortTy) (k : Nat) : Map :=
  fun t i => if s = t ∧ k ≤ i then i+1 else i

def comp (r q : Map) : Map := fun s i => r s (q s i)

def num (r : Map) : NumTm → NumTm
  | .zero => .zero
  | .var i => .var (r .nat i)
  | .succ x => .succ (num r x)
  | .add x y => .add (num r x) (num r y)
  | .mul x y => .mul (num r x) (num r y)

def tm (r : Map) : Tm → Tm
  | .num x => .num (num r x)
  | .setVar s i => .setVar s (r (.set s) i)

def fm (r : Map) : Fm → Fm
  | .bot => .bot
  | .eq s x y => .eq s (tm r x) (tm r y)
  | .mem s x y => .mem s (tm r x) (tm r y)
  | .neg x => .neg (fm r x)
  | .imp x y => .imp (fm r x) (fm r y)
  | .and x y => .and (fm r x) (fm r y)
  | .or x y => .or (fm r x) (fm r y)
  | .all s x => .all s (fm (up r s) x)
  | .ex s x => .ex s (fm (up r s) x)

variable {c d : Ctx} {s t : SortTy} {x y : Fm} {r q : Map} {u v : Tm}

theorem up_comm (r : Map) (s t : SortTy) : up (up r s) t = up (up r t) s := by
  funext a
  by_cases e : t = a <;> by_cases f : s = a <;> simp [up,e,f]

theorem up_comp (r q : Map) (s : SortTy) : up (comp r q) s = comp (up r s) (up q s) := by
  funext a i
  by_cases e : s = a
  · cases i <;> simp [up,comp,e,raised]
  · simp [up,comp,e]

theorem up_bump (s t : SortTy) (k : Nat) :
    up (bump s k) t = bump s (under s t k) := by
  funext a i
  by_cases g : t = a
  · subst t
    cases i <;> by_cases e : s = a <;> simp [up,raised,bump,under,e,apply_ite]
  · by_cases e : s = a
    · subst s; simp [up,bump,under,g,Ne.symm g]
    · simp [up,bump,g,e]

theorem num_bump (s : SortTy) (k : Nat) (x : NumTm) :
    num (bump s k) x = if s = .nat then x.lift k else x := by
  induction x <;> by_cases e : s = .nat <;>
    simp_all [num,bump,NumTm.lift,apply_ite]

theorem tm_bump (s : SortTy) (k : Nat) (x : Tm) : tm (bump s k) x = x.lift s k := by
  cases x with
  | num x => cases s <;> simp [tm,num_bump,Tm.lift]
  | setVar a i => simp [tm,bump,Tm.lift,apply_ite]

theorem fm_bump (s : SortTy) (k : Nat) (x : Fm) : fm (bump s k) x = x.lift s k := by
  induction x generalizing k <;> simp_all [fm,Fm.lift,tm_bump,up_bump]

theorem num_comp (r q : Map) (x : NumTm) : num (comp r q) x = num r (num q x) := by
  induction x <;> simp_all [num,comp]

theorem tm_comp (r q : Map) (x : Tm) : tm (comp r q) x = tm r (tm q x) := by
  cases x with
  | num x => exact congrArg Tm.num (num_comp r q x)
  | setVar => rfl

theorem fm_comp (r q : Map) (x : Fm) : fm (comp r q) x = fm r (fm q x) := by
  induction x generalizing r q <;> simp_all [fm,up_comp,tm_comp]

theorem bump0 (r : Map) (s : SortTy) :
    comp (up r s) (bump s 0) = comp (bump s 0) r := by
  funext t i
  by_cases e : s = t <;> simp [comp,bump,up,e,raised]

theorem tm_lift (r : Map) (s : SortTy) (u : Tm) :
    tm (up r s) (u.lift s 0) = (tm r u).lift s 0 := by
  rw [←tm_bump,←tm_bump,←tm_comp,←tm_comp,bump0]

theorem fm_lift (r : Map) (s : SortTy) (x : Fm) :
    fm (up r s) (x.lift s 0) = (fm r x).lift s 0 := by
  rw [←fm_bump,←fm_bump,←fm_comp,←fm_comp,bump0]

theorem tm_ty (r : Map) (u : Tm) : (tm r u).ty = u.ty := by cases u <;> rfl
theorem lift_ty (s : SortTy) (k : Nat) (u : Tm) : (u.lift s k).ty = u.ty := by
  rw [←tm_bump,tm_ty]

end Z3Source.Diagram.Ren

