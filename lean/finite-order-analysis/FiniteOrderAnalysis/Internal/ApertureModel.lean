import GradedClocks.Internal.ApertureFormula

/-! External full-set semantics for the pinned no-choice sequent checker.
All assignments are total. The denotation of a term at a mismatched
sort uses a default value, never needed by a checked instantiation. -/
namespace Aperture.Model
open Z3Source

@[reducible] def D : SortTy → Type
  | .nat => Nat
  | .set s => D s → Prop

def empty : (s : SortTy) → D s
  | .nat => (0 : Nat)
  | .set _ => fun _ => False

abbrev Env := (s : SortTy) → Nat → D s

def put {α : Type} (k : Nat) (x : α) (v : Nat → α) (i : Nat) :=
  if i = k then x else if k < i then v (i-1) else v i

def ins (ρ : Env) (s : SortTy) (k : Nat) (x : D s) : Env :=
  fun t => if h : s = t then put k (h ▸ x) (ρ t) else ρ t

def bind (ρ : Env) (s : SortTy) (x : D s) := ins ρ s 0 x

theorem self (ρ : Env) (s k x) : ins ρ s k x s = put k x (ρ s) := by simp [ins]
theorem other (ρ : Env) {s t} (ne : s ≠ t) (k x) : ins ρ s k x t = ρ t := by simp [ins,ne]
theorem front (ρ : Env) (s x) : bind ρ s x s = Formula.push x (ρ s) := by
  rw [bind,self]
  funext i
  cases i <;> simp [put,Formula.push]

theorem commute (ρ : Env) (s t k x y) :
    ins (bind ρ t y) s (under s t k) x = bind (ins ρ s k x) t y := by
  funext u
  by_cases e : s = t
  · subst t
    by_cases h : s = u
    · subst u
      rw [self,front,front,self]
      funext i
      cases i <;> simp [under,put,Formula.push]
      rename_i n
      cases n <;> simp_all
    · simp [bind,other _ h]
  · by_cases h : s = u
    · subst u
      simp [bind,other _ (Ne.symm e),self,under,e]
    · by_cases j : t = u
      · subst u
        simp [bind,other _ e,self]
      · simp [bind,other _ h,other _ j]

def term (ρ : Env) (s : SortTy) : Tm → D s
  | .num t => if h : SortTy.nat = s then h ▸ (show D .nat from Formula.num (ρ .nat) t)
              else empty s
  | .setVar a i => if h : SortTy.set a = s then h ▸ ρ (.set a) i else empty s

theorem varZero (ρ : Env) (s : SortTy) : term ρ s (Tm.var0 s) = ρ s 0 := by
  cases s <;> simp [Tm.var0,term,Formula.num]

theorem numLift (v : Formula.Val) (k x) (t : NumTm) :
    Formula.num (put k x v) (t.lift k) = Formula.num v t := by
  induction t with
  | var i =>
    simp only [NumTm.lift]
    split <;> simp only [Formula.num,put] <;> split <;> try omega
    all_goals split <;> simp_all <;> omega
  | _ => simp_all [NumTm.lift,Formula.num]

theorem numSubst (v : Formula.Val) (k) (u t : NumTm) :
    Formula.num v (NumTm.subst k u t) = Formula.num (put k (Formula.num v u) v) t := by
  induction t with
  | var i =>
    simp only [NumTm.subst,Formula.num,put]
    split <;> first | rfl | split <;> rfl
  | _ => simp_all [NumTm.subst,Formula.num]

theorem termLift (ρ : Env) (s k x a t) :
    term (ins ρ s k x) a (Tm.lift s k t) = term ρ a t := by
  cases t with
  | num u =>
    cases s with
    | nat =>
      by_cases e : SortTy.nat = a
      · subst a; exact numLift (ρ .nat) k x u
      · simp [Tm.lift,term,e]
    | set => simp [Tm.lift,term,other _ (show SortTy.set _ ≠ .nat by simp)]
  | setVar b i =>
    by_cases h : s = .set b
    · subst s
      simp only [Tm.lift,true_and]
      split <;> simp [term,self,put] <;> grind
    · simp [Tm.lift,h,term,other _ h]

theorem termSubst (ρ : Env) (s k a t w) (hw : w.ty = s) :
    term ρ a (Tm.subst s k w t) = term (ins ρ s k (term ρ s w)) a t := by
  cases t with
  | num u =>
    cases w <;> simp only [Tm.ty] at hw <;> subst s
    · rename_i w
      by_cases e : SortTy.nat = a
      · subst a
        simp [Tm.subst,term]
        exact numSubst (ρ .nat) k w u
      · simp [Tm.subst,term,e]
    · simp [Tm.subst,term,other _ (show SortTy.set _ ≠ .nat by simp)]
  | setVar b i =>
    by_cases h : s = .set b
    · rw [h] at hw ⊢
      rw [Tm.subst,ite_eq_left rfl]
      by_cases e : i = k
      · subst i
        by_cases t : SortTy.set b = a
        · subst a; simp [term,self,put]
        · cases w <;> simp [Tm.ty] at hw
          subst_vars
          simp [term,t]
      · simp only [ite_eq_right e]
        split <;> simp [term,self,put,e] <;> grind
    · simp [Tm.subst,h,term,other _ h]


def holds (ρ : Env) : Fm → Prop
  | .bot => False
  | .eq s x y => term ρ s x = term ρ s y
  | .mem s x y => (show D s → Prop from term ρ (.set s) y) (term ρ s x)
  | .neg a => ¬holds ρ a
  | .and a b => holds ρ a ∧ holds ρ b
  | .or a b => holds ρ a ∨ holds ρ b
  | .imp a b => holds ρ a → holds ρ b
  | .all s a => ∀ x, holds (bind ρ s x) a
  | .ex s a => ∃ x, holds (bind ρ s x) a

theorem lift (ρ : Env) (s k x a) :
    holds (ins ρ s k x) (Fm.lift s k a) ↔ holds ρ a := by
  induction a generalizing ρ k with
  | all t a ih | ex t a ih =>
    simp only [Fm.lift,holds,← commute ρ s t k,ih]
  | _ => simp_all [Fm.lift,holds,termLift]

theorem tyLift (s : SortTy) (k : Nat) (w : Tm) : (w.lift s k).ty = w.ty := by
  cases w <;> cases s <;> simp [Tm.lift] <;> first | rfl | split <;> rfl

theorem substFm (ρ : Env) (s k a w) (hw : Tm.ty w = s) :
    holds ρ (Fm.subst s k w a) ↔ holds (ins ρ s k (term ρ s w)) a := by
  induction a generalizing ρ k w with
  | all t a ih | ex t a ih =>
    have child (y : D t) := ih (bind ρ t y) (under s t k) (w.lift t 0) ((tyLift _ _ _).trans hw)
    have sub (y : D t) : term (bind ρ t y) s (w.lift t 0) = term ρ s w := termLift _ _ _ _ _ _
    simp only [Fm.subst,holds,child,sub,commute]
  | _ => simp_all [Fm.subst,holds,termSubst _ _ _ _ _ _ hw]

#print axioms lift
#print axioms substFm
end Aperture.Model
