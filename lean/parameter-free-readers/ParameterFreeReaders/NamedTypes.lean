import ParameterFreeReaders.RawTyping

namespace ParameterFreeReaders

namespace Ty

theorem rename_id (a : Ty) : a.rename id = a := by
  induction a with
  | nat | var => rfl
  | arr a b ia ib => simp [rename,ia,ib]
  | all b ih =>
    have eq : liftRen id = id := by funext n; cases n <;> rfl
    simp [rename,eq,ih]

theorem rename_agree (a : Ty) {n} (h : a.closedAt n) (r s : Nat → Nat)
    (eq : ∀ i, i<n → r i=s i) : a.rename r = a.rename s := by
  induction a generalizing n r s with
  | nat => rfl
  | var i => simp only [rename]; rw [eq i h]
  | arr a b ia ib =>
    simp only [closedAt] at h
    simp [rename, ia h.1 r s eq, ib h.2 r s eq]
  | all b ih =>
    simp only [rename]
    congr 1
    apply ih h
    intro i hi
    cases i with
    | zero => rfl
    | succ j => simp [liftRen,eq j (by omega)]

theorem rename_closed (a : Ty) (h : a.closedAt 0) (r : Nat → Nat) :
    a.rename r = a := by
  rw [rename_agree a h r id (fun i hi => by omega),rename_id]

theorem subst_var (a : Ty) : a.subst Ty.var = a := by
  induction a with
  | nat | var => rfl
  | arr a b ia ib => simp [subst,ia,ib]
  | all b ih =>
    have eq : liftSub Ty.var = Ty.var := by funext n; cases n <;> rfl
    simp [subst,eq,ih]

theorem subst_agree (a : Ty) {n} (h : a.closedAt n) (r s : Nat → Ty)
    (eq : ∀ i, i<n → r i=s i) : a.subst r = a.subst s := by
  induction a generalizing n r s with
  | nat => rfl
  | var i => exact eq i h
  | arr a b ia ib =>
    simp only [closedAt] at h
    simp [subst, ia h.1 r s eq, ib h.2 r s eq]
  | all b ih =>
    simp only [subst]
    congr 1
    apply ih h
    intro i hi
    cases i with
    | zero => rfl
    | succ j => simp [liftSub,eq j (by omega)]

theorem subst_closed (a : Ty) (h : a.closedAt 0) (s : Nat → Ty) :
    a.subst s = a := by
  rw [subst_agree a h s Ty.var (fun i hi => by omega),subst_var]

theorem closed_mono {a : Ty} {m n : Nat} (h : a.closedAt m) (hm : m≤n) :
    a.closedAt n := by
  induction a generalizing m n with
  | nat => trivial
  | var i => exact Nat.lt_of_lt_of_le h hm
  | arr a b ia ib => exact ⟨ia h.1 hm,ib h.2 hm⟩
  | all b ih => exact ih h (by omega)

end Ty

inductive NamedTy where
  | nat : NamedTy
  | var : Nat → NamedTy
  | named : Nat → NamedTy
  | arr : NamedTy → NamedTy → NamedTy
  | all : NamedTy → NamedTy
  deriving DecidableEq, Repr

namespace NamedTy

/-- Local types S: Nat, variables, names, local arrows. -/
def localType : NamedTy → Prop
  | .nat | .var _ | .named _ => True
  | .arr a b => localType a ∧ localType b
  | .all _ => False

/-- General types A: local types, local-domain arrows and universals. -/
def general : NamedTy → Prop
  | .nat | .var _ | .named _ => True
  | .arr a b => localType a ∧ general b
  | .all b => general b

def closedAt (n : Nat) : NamedTy → Prop
  | .nat | .named _ => True
  | .var i => i<n
  | .arr a b => closedAt n a ∧ closedAt n b
  | .all b => closedAt (n+1) b

def namesBelow (n : Nat) : NamedTy → Prop
  | .nat | .var _ => True
  | .named i => i<n
  | .arr a b => namesBelow n a ∧ namesBelow n b
  | .all b => namesBelow n b

def rename (r : Nat → Nat) : NamedTy → NamedTy
  | .nat => .nat
  | .var i => .var (r i)
  | .named i => .named i
  | .arr a b => .arr (rename r a) (rename r b)
  | .all b => .all (rename (Ty.liftRen r) b)

def liftSub (s : Nat → NamedTy) : Nat → NamedTy
  | 0 => .var 0
  | i+1 => rename Nat.succ (s i)

def subst (s : Nat → NamedTy) : NamedTy → NamedTy
  | .nat => .nat
  | .var i => s i
  | .named i => .named i
  | .arr a b => .arr (subst s a) (subst s b)
  | .all b => .all (subst (liftSub s) b)

def instantiate (b a : NamedTy) : NamedTy :=
  subst (fun i => match i with | 0 => a | j+1 => .var j) b

/-- Expand each immutable type name using its actual resolved closed
type. No computation term is changed. -/
def expand (E : Nat → Ty) : NamedTy → Ty
  | .nat => .nat
  | .var i => .var i
  | .named i => E i
  | .arr a b => .arr (expand E a) (expand E b)
  | .all b => .all (expand E b)

theorem expand_rename (E : Nat → Ty) (closed : ∀ i, (E i).closedAt 0)
    (a : NamedTy) (r : Nat → Nat) :
    expand E (a.rename r) = (expand E a).rename r := by
  induction a generalizing r with
  | nat | var => rfl
  | named i => exact (Ty.rename_closed _ (closed i) r).symm
  | arr a b ia ib => simp [rename,expand,Ty.rename,ia,ib]
  | all b ih => simp [rename,expand,Ty.rename,ih]

theorem expand_subst (E : Nat → Ty) (closed : ∀ i, (E i).closedAt 0)
    (a : NamedTy) (s : Nat → NamedTy) :
    expand E (a.subst s) = (expand E a).subst (fun i => expand E (s i)) := by
  induction a generalizing s with
  | nat | var => rfl
  | named i => exact (Ty.subst_closed _ (closed i) _).symm
  | arr a b ia ib => simp [subst,expand,Ty.subst,ia,ib]
  | all b ih =>
    simp only [subst,expand,Ty.subst]
    congr 1
    rw [ih]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ j => exact expand_rename E closed (s j) Nat.succ

theorem expand_instantiate (E : Nat → Ty) (closed : ∀ i, (E i).closedAt 0)
    (a b : NamedTy) :
    expand E (b.instantiate a) = (expand E b).instantiate (expand E a) := by
  unfold instantiate Ty.instantiate
  rw [expand_subst E closed]
  congr 1
  funext i
  cases i <;> rfl

theorem expand_closedAt (E : Nat → Ty) (closed : ∀ i, (E i).closedAt 0)
    (a : NamedTy) {n} (h : a.closedAt n) : (expand E a).closedAt n := by
  induction a generalizing n with
  | nat => trivial
  | var i => exact h
  | named i => exact Ty.closed_mono (closed i) (by omega)
  | arr a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | all b ih => exact ih h

theorem expand_agree {a : NamedTy} {n : Nat} (h : a.namesBelow n)
    {E F : Nat → Ty} (eq : ∀ i, i<n → E i=F i) : expand E a=expand F a := by
  induction a with
  | nat | var => rfl
  | named i => exact eq i h
  | arr a b ia ib => simp [expand,ia h.1,ib h.2]
  | all b ih => simp [expand,ih h]

theorem names_mono {a : NamedTy} {m n : Nat} (h : a.namesBelow m) (hm : m≤n) :
    a.namesBelow n := by
  induction a with
  | nat | var => trivial
  | named i => exact Nat.lt_of_lt_of_le h hm
  | arr a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | all b ih => exact ih h

end NamedTy

#print axioms Ty.rename_closed
#print axioms NamedTy.expand_subst
#print axioms NamedTy.expand_closedAt
#print axioms NamedTy.expand_agree

end ParameterFreeReaders
