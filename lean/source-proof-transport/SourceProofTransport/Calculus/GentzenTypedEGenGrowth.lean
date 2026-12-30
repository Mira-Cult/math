import SourceProofTransport.Calculus.GentzenTypedEScopedFee

namespace Aperture.Tier.GentzenTypedECompositional.Scoped.Growth
open Aperture.Pure.Oracle (E Data Dialogue Job Eval Has)
open Aperture.Pure (extend)
open Native.Ask (Check)

abbrev T := Ty.var 0
def U : Ty := .all 0 (.arr T T)

-- This IsValue term has the compiler's Spec rule, not a new opcode.
-- Each old polymorphic closure is specialized at the current A→A.
def cont : E :=
  .bind (.ret 1) (.bind (.lam (.ret 2)) (.bind (.call 1 0) (.call 0 3)))
def grow : E := .lam (.lam cont)

def request (A : Ty) : Check 0 [A,U] (.ret 1) (.arr (.arr A A) (.arr A A)) :=
  .spec (g:=0) (j:=0) (m:=.ret 1) (a:=.arr T T) (.arr A A) (by decide) trivial (.ret rfl)

def typed : Check 0 [] grow (.arr U U) :=
  .lam (.gen trivial (.lam
    (.bind (request T)
      (.bind (a := .arr T T) (.lam (.ret rfl))
        (.bind (a := .arr T T) (.call (a := .arr T T) rfl rfl)
          (.call (a := T) rfl rfl))))))

def tyTower : Nat → Ty → Ty
  | 0,A => A
  | n+1,A => tyTower n (.arr A A)

def tyHeight : Ty → Nat
  | .ground | .var _ => 0
  | .arr a b => max (tyHeight a) (tyHeight b) + 1
  | .all _ b | .app _ _ b => tyHeight b + 1

theorem tower_height (n : Nat) (A : Ty) : tyHeight (tyTower n A) = tyHeight A + n := by
  induction n generalizing A with
  | zero => simp [tyTower]
  | succ n ih => simp [tyTower,ih,tyHeight,Nat.add_assoc,Nat.add_comm]

def requests : Nat → Ty → List Ty
  | 0,_ => []
  | n+1,A => .arr A A :: requests n (.arr A A)

theorem deepest_request (n : Nat) (A : Ty) : tyTower (n+1) A ∈ requests (n+1) A := by
  induction n generalizing A with
  | zero => simp [tyTower,requests]
  | succ n ih =>
    exact List.mem_cons_of_mem _ (ih (.arr A A))

theorem no_finite_type_height_cap (limit : Nat) :
    ∃ A : Ty, A ∈ requests (limit+1) .ground ∧ limit < tyHeight A := by
  exact ⟨_,deepest_request limit .ground,by rw [tower_height]; simp [tyHeight]⟩

private theorem bindLeaf {ρ : Env} {f b : E} {v : Data} {d : Dialogue}
    (e : Eval (.run f ρ) (.leaf v))
    (k : Eval (.run b (extend v ρ)) d) : Eval (.run (.bind f b) ρ) d := by
  refine Eval.bind (k := fun _ => d) e ?_
  intro x hx
  cases hx
  exact k

def held : Nat → Env → Data
  | 0,ρ => .clos (.ret 0) ρ
  | n+1,ρ => .clos cont (extend (held n ρ) ρ)

theorem real_grow (n : Nat) (ρ : Env) :
    Eval (.invoke (.clos (.lam cont) ρ) (held n ρ)) (.leaf (held (n+1) ρ)) := .beta .lam

/-- Each actual recursive demand invokes the old captured polymorphic
closure with exactly the K created in this frame. The type trace is an
erased checker-side companion, not a historical runtime type stamp. -/
inductive Demand (ρ : Env) : (n : Nat) → Ty → Data → Type where
  | empty (A : Ty) (x : Data) : Demand ρ 0 A x
  | nested {n A x}
      (typed : Check 0 [A,U] (.ret 1) (.arr (.arr A A) (.arr A A)))
      (old : Demand ρ n (.arr A A)
        (.clos (.ret 2) (extend (held n ρ) (extend x (extend (held n ρ) ρ))))) :
      Demand ρ (n+1) A x

def canonical (ρ : Env) (n : Nat) (A : Ty) (x : Data) : Demand ρ n A x :=
  match n with
  | 0 => .empty A x
  | n+1 => .nested (request A) (canonical ρ n _ _)

def Demand.operands {ρ n A x} (d : Demand ρ n A x) : List Ty :=
  match d with
  | .empty _ _ => []
  | @Demand.nested _ _ A _ _ old => .arr A A :: old.operands

theorem exact_operands {ρ n A x} (d : Demand ρ n A x) :
    d.operands = requests n A := by
  induction d with
  | empty => rfl
  | nested proof old ih => simp [Demand.operands,requests,ih]

theorem Demand.evaluates {ρ n A x} (d : Demand ρ n A x) :
    Eval (.invoke (held n ρ) x) (.leaf x) := by
  induction d with
  | empty => exact .beta .ret
  | @nested n A x proof old ih =>
    let k := Data.clos (.ret 2) (extend (held n ρ) (extend x (extend (held n ρ) ρ)))
    apply Eval.beta
    unfold cont
    apply bindLeaf (v := held n ρ) .ret
    apply bindLeaf (v := k) .lam
    apply bindLeaf (v := k) (.call ih)
    exact .call (.beta .ret)

theorem typed_normal_but_unbounded_type_family (ρ : Env) (x : Data) (limit : Nat) :
    ∃ (d : Demand ρ (limit+1) .ground x),
      Eval (.invoke (held (limit+1) ρ) x) (.leaf x) ∧
      ∃ a ∈ d.operands, limit < tyHeight a := by
  let d := canonical ρ (limit+1) .ground x
  refine ⟨d,d.evaluates,?_⟩
  rw [exact_operands]
  exact no_finite_type_height_cap limit

/-- A same-grade typed application need not decrease its type size and
need not fit this intentionally narrow scalar fee checker. -/
theorem no_uniform_fit_for_grow (k : Nat) : (annotate k typed).isNone = true := by
  have tooHigh : ¬ (1 + (1 + ((k + 1) + (k + 1) + 1) + 1) + 1) + 1 ≤ k := by omega
  by_cases cap : 2 ≤ k
  · simp [typed,request,annotate,cap,tooHigh,bind,Option.bind] <;> rfl
  · simp [typed,request,annotate,cap,bind,Option.bind] <;> rfl

private theorem billBindLeaf {ρ : Env} {f b : E} {v out : Data} {n q : Nat}
    (e : Bill (.run f ρ) (.leaf v) n)
    (k : Bill (.run b (extend v ρ)) (.leaf out) q) :
    Bill (.run (.bind f b) ρ) (.leaf out) (n+q+1) := by
  refine Bill.bind (k := fun _ => .leaf out) e ?_
  intro y hy
  cases hy
  exact k

/-- Rank obtained from actual predecessor closure ancestry, not from
the (increasing) current instantiation type height. The Bill keeps
the same source-typed demanded role and erases to the original Eval. -/
theorem Demand.actual_bill {ρ n A x} (d : Demand ρ n A x) :
    Bill (.invoke (held n ρ) x) (.leaf x) (2+10*n) := by
  induction d with
  | empty => exact .beta .ret
  | @nested n A x proof old ih =>
    let pre := extend x (extend (held n ρ) ρ)
    let withU := extend (held n ρ) pre
    let k := Data.clos (.ret 2) withU
    let withK := extend k withU
    have p0 : Bill (.run (.ret 1) pre) (.leaf (held n ρ)) 1 := .ret
    have p1 : Bill (.run (.lam (.ret 2)) withU) (.leaf k) 1 := .lam
    have p2 : Bill (.run (.call 1 0) withK) (.leaf k) (2+10*n+1) := .call ih
    have p3 : Bill (.run (.call 0 3) (extend k withK)) (.leaf x) 3 := .call (.beta .ret)
    have cost : (1+(1+((2+10*n+1)+3+1)+1)+1)+1 = 2+10*(n+1) := by omega
    have inner := billBindLeaf p2 p3
    have middle := billBindLeaf p1 inner
    have outer := billBindLeaf p0 middle
    have d := Bill.beta outer
    exact cost ▸ d

theorem ancestry_rank {ρ n A x} (d : Demand ρ n A x) (g : Aperture.Descent.Stream) :
    ∃ visits, visits ≤ 2+10*n ∧ Steps g visits [certified d.actual_bill] [] := by
  obtain ⟨visits,remaining,p⟩ := clears_within_budget g [certified d.actual_bill]
  exact ⟨visits,by simpa [weight,certified] using remaining,p⟩

#print axioms Demand.actual_bill
#print axioms ancestry_rank
#print axioms typed_normal_but_unbounded_type_family
#print axioms no_uniform_fit_for_grow

end Aperture.Tier.GentzenTypedECompositional.Scoped.Growth
