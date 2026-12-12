import PAStep
/-! Ordinary capture-free formula substitution for the extra unary
predicate, compiled by structural recursion on finite proof data. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

namespace Remap

def term (s : Nat → Nat) : Term → Term
  | .zero => .zero
  | .var i => .var (s i)
  | .succ t => .succ (term s t)
  | .add t u => .add (term s t) (term s u)
  | .mul t u => .mul (term s t) (term s u)

def expr (s : Nat → Nat) : PA.Form → PA.Form
  | .eq t u => .eq (term s t) (term s u)
  | .lt t u => .lt (term s t) (term s u)
  | .imp p q => .imp (expr s p) (expr s q)
  | .neg p => .neg (expr s p)
  | .all n p => .all (s n) (expr s p)

def scopeT : Term → Nat
  | .var i => i+1
  | .zero => 0
  | .succ t => scopeT t
  | .add t u | .mul t u => max (scopeT t) (scopeT u)

def scope : Form → Nat
  | .eq t u | .lt t u => max (scopeT t) (scopeT u)
  | .probe t => scopeT t
  | .imp p q => max (scope p) (scope q)
  | .neg p => scope p
  | .all x p => max (x+1) (scope p)

def vars (k : Nat) := fun i => k+i

theorem freeTerm {s : Nat → Nat} {t : Term} {j : Nat}
    (h : j ∈ (term s t).vars) : ∃ i ∈ t.vars, s i = j := by
  induction t with
  | zero => contradiction
  | var i => exact ⟨i,by simp [Term.vars],Eq.symm (by simpa [term,Term.vars] using h)⟩
  | succ t g => exact g h
  | add t u a b | mul t u a b =>
    simp only [term,Term.vars,List.mem_append] at h ⊢
    rcases h with l|l
    · obtain ⟨i,o,e⟩ := a l; exact ⟨i,.inl o,e⟩
    · obtain ⟨i,o,e⟩ := b l; exact ⟨i,.inr o,e⟩

theorem freeExpr {s : Nat → Nat} {p : PA.Form} {j : Nat}
    (h : j ∈ (expr s p).freeVars) : ∃ i ∈ p.freeVars, s i = j := by
  induction p with
  | eq t u | lt t u =>
    simp only [expr,PA.Form.freeVars,List.mem_append] at h ⊢
    rcases h with l|l
    · obtain ⟨i,o,e⟩ := freeTerm l; exact ⟨i,.inl o,e⟩
    · obtain ⟨i,o,e⟩ := freeTerm l; exact ⟨i,.inr o,e⟩
  | neg p g => exact g h
  | imp p q a b =>
    simp only [expr,PA.Form.freeVars,List.mem_append] at h ⊢
    rcases h with l|l
    · obtain ⟨i,o,e⟩ := a l; exact ⟨i,.inl o,e⟩
    · obtain ⟨i,o,e⟩ := b l; exact ⟨i,.inr o,e⟩
  | all x p g =>
    simp [expr,PA.Form.freeVars] at h ⊢
    obtain ⟨i,e,w⟩ := g h.1
    exact ⟨i,⟨e,fun a => h.2 (w.symm.trans (congrArg _ a))⟩,w⟩

variable {k x : Nat} {p : Form}
def high (k : Nat) (u : Term) := ∀ i ∈ u.vars, k ≤ i

theorem raised (k : Nat) (t : Term) : high k (term (vars k) t) := by
  intro i v
  obtain ⟨a,_,rfl⟩ := freeTerm v
  exact Nat.le_add_right _ _

theorem beforeT {t : Term} {j : Nat} (u : scopeT t ≤ k) (w : k ≤ j) : j ∉ t.vars := by
  induction t with
  | zero => simp [Term.vars]
  | var => simp [scopeT,Term.vars] at u ⊢;omega
  | succ _ i => exact i u
  | add _ _ i s | mul _ _ i s =>
    simp [Nat.max_le,scopeT,Term.vars] at u ⊢
    exact ⟨i u.1,s u.2⟩

theorem safeBasic {v : Term} (h : scope p ≤ k) (g : high k v) :
    SafeSubst x v p := by
  induction p with
  | all y p i =>
    simp [Nat.max_le,scope] at h
    exact .inr ⟨fun w => Nat.not_lt_of_ge (g y w) h.1,i h.2⟩
  | imp _ _ i s => simp [Nat.max_le,scope] at h;exact ⟨i h.1,s h.2⟩
  | neg _ i => exact i h
  | _ => trivial

theorem safeLow {u v : Term} (h : scope p ≤ k) (g : high k v) :
    SafeSubst x v (p.subst 20 u) := by
  induction p with
  | all y p i =>
    simp [Nat.max_le,scope] at h
    have a : y ∉ v.vars := fun w => Nat.not_lt_of_ge (g y w) h.1
    rw [Form.subst]
    split
    · exact .inr ⟨a,safeBasic h.2 g⟩
    · exact .inr ⟨a,i h.2⟩
  | imp _ _ i s => simp [Nat.max_le,scope] at h;exact ⟨i h.1,s h.2⟩
  | neg _ i => exact i h
  | _ => trivial

theorem lowPlug {j : Nat} (s : Term) (u : Term) (r : Term)
    (h : scopeT r ≤ k) (w : k ≤ j) :
    (r.subst 20 s).subst j u = r.subst 20 (s.subst j u) := by
  induction r with
  | var i => simp only [scopeT] at h; by_cases q : i = 20 <;>
      simp [Term.subst,q,show i ≠ j by omega]
  | zero => rfl
  | succ r g => exact congrArg Term.succ (g h)
  | add _ _ g p | mul _ _ g p =>
    simp [Nat.max_le,scopeT] at h
    simp [Term.subst,g h.1,p h.2]

theorem untouched {j : Nat} {u : Term} (h : scope p ≤ k) (w : k ≤ j) :
    p.subst j u = p := by
  have a (t : Term) (e : scopeT t ≤ k) : t.subst j u = t := by
    induction t with
    | zero => rfl
    | var i => simp only [scopeT] at e;simp [Term.subst,show i≠j by omega]
    | succ t l => exact congrArg Term.succ (l e)
    | add _ _ l r | mul _ _ l r =>
      simp [Nat.max_le,scopeT] at e; simp [Term.subst,l e.1,r e.2]
  induction p with
  | eq _ _ | lt _ _ => simp [Nat.max_le,scope] at h; simp [Form.subst,a _ h.1,a _ h.2]
  | probe _ => exact congrArg Form.probe (a _ h)
  | imp _ _ i s => simp [Nat.max_le,scope] at h; simp [Form.subst,i h.1,s h.2]
  | neg _ i => exact congrArg Form.neg (i h)
  | all y p i => simp [Nat.max_le,scope] at h; simp [Form.subst,i h.2]

theorem composed {j : Nat} (s u : Term) (h : scope p ≤ k) (w : k ≤ j) :
    (p.subst 20 s).subst j u = p.subst 20 (s.subst j u) := by
  induction p with
  | eq t r | lt t r =>
    simp [Nat.max_le,scope] at h
    simp [Form.subst,lowPlug s u t h.1 w,lowPlug s u r h.2 w]
  | probe t => exact congrArg Form.probe (lowPlug _ _ _ h w)
  | neg p l => exact congrArg Form.neg (l h)
  | imp _ _ g t => simp [Nat.max_le,scope] at h; simp [Form.subst,g h.1,t h.2]
  | all y r g =>
    simp [Nat.max_le,scope] at h
    by_cases l : y=20
    · simp [Form.subst,l,untouched h.2 w (u:=u)]
    · simp [Form.subst,l,g h.2,show y ≠ j by omega]


theorem absent {j : Nat} (h : scope p ≤ k) (w : k ≤ j) : j ∉ p.freeVars := by
  induction p with
  | eq _ _ | lt _ _ =>
    simp [scope,Nat.max_le] at h
    simp only [Form.freeVars,List.mem_append,not_or]
    exact ⟨beforeT h.1 w,beforeT h.2 w⟩
  | probe _ => exact beforeT h w
  | imp _ _ a b =>
    simp [scope,Nat.max_le] at h
    simp only [Form.freeVars,List.mem_append,not_or]
    exact ⟨a h.1,b h.2⟩
  | neg _ a => exact a h
  | all i _ a =>
    simp [scope,Nat.max_le] at h
    simp [Form.freeVars,a h.2]

theorem freeSub {j : Nat} (t : Term) (h : j ∈ (p.subst x t).freeVars)
    (n : j ∉ t.vars) : j ∈ p.freeVars := by
  have termFree (r : Term) (u : j ∈ (r.subst x t).vars) : j ∈ r.vars := by
    induction r with
    | zero => exact u
    | var i =>
      by_cases q : i = x
      · simp [Term.subst,q,n] at u
      · simpa [Term.subst,q] using u
    | succ _ l => exact l u
    | add _ _ l r | mul _ _ l r =>
      simp only [Term.subst,Term.vars,List.mem_append] at u ⊢
      exact u.imp l r
  induction p with
  | eq _ _ | lt _ _ =>
    simp only [Form.subst,Form.freeVars,List.mem_append] at h ⊢
    exact h.imp (termFree _) (termFree _)
  | probe _ => exact termFree _ h
  | imp _ _ a b =>
    simp only [Form.subst,Form.freeVars,List.mem_append] at h ⊢
    exact h.imp a b
  | neg _ i => exact i h
  | all i p a =>
    rw [Form.subst] at h
    split at h
    · exact h
    · simp [Form.freeVars] at h ⊢
      exact ⟨a h.1,h.2⟩

theorem raisedSubst (k x : Nat) (t u : Term) :
    term (vars k) (t.subst x u) =
      (term (vars k) t).subst (vars k x) (term (vars k) u) := by
  induction t with
  | zero => rfl
  | var i =>
    by_cases q : i = x
    · simp [term,Term.subst,q]
    · simp [term,Term.subst,q,vars]
  | succ _ a => exact congrArg Term.succ a
  | add _ _ a b | mul _ _ a b => simp [term,Term.subst,a,b]


end Remap
end PALogic.Spec.PA.Unary.Fib
