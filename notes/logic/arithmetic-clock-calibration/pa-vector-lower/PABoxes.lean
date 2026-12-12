import PAStep
import PAVector
import PAProgram
/-! Concrete arithmetic realization of all four ports by public PR syntax.
The graph correctness statement used here concerns standard numerals only. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

open Aperture.Bridge
open PALogic.PATrace
namespace Code

def bump : Term → Term
 | .var i => .var (64+i)
 | .zero => .zero
 | .succ t => .succ (bump t)
 | .add t u => .add (bump t) (bump u)
 | .mul t u => .mul (bump t) (bump u)

def shift : PA.Form → PA.Form
 | .eq t u => .eq (bump t) (bump u)
 | .lt t u => .lt (bump t) (bump u)
 | .neg p => .neg (shift p)
 | .imp p q => .imp (shift p) (shift q)
 | .all i p => .all (64+i) (shift p)

def back (ρ : Env) : Env := fun i => ρ (64+i)

theorem bump_ok (ρ : Env) (t : Term) : (bump t).eval ρ = t.eval (back ρ) := by
  induction t <;> simp [bump,Term.eval, *] <;> rfl

theorem shift_ok (ρ : Env) (p : PA.Form) : (shift p).holds ρ ↔ p.holds (back ρ) := by
  induction p generalizing ρ with
  | all x q h =>
    rw [shift, PA.Form.holds,PA.Form.holds]
    apply forall_congr'
    intro n
    have q : back (ρ.update (64+x) n) = (back ρ).update x n := by
      funext i; simp [Env.update,back]
    rw [h,q]
  | _ => simp [shift,bump_ok,PA.Form.holds, *]

theorem shift_safe (p : PA.Form) (n : Nat) (t : Term) (h : ∀ i ∈ t.vars, i < 64) :
    PA.SafeSubst n t (shift p) := by
  induction p with
  | imp _ _ a b => exact ⟨a,b⟩
  | neg _ a => exact a
  | all i _ a => exact .inr ⟨fun z => by have := h _ z; omega,a⟩
  | _ => trivial

theorem bump_support (t : Term) (i : Nat) (h : i ∈ (bump t).vars) :
    ∃ j ∈ t.vars, i = 64+j := by
  induction t with
  | zero => contradiction
  | var j => exact ⟨j,by simp [Term.vars],by simpa [bump,Term.vars] using h⟩
  | succ _ a => exact a h
  | add x y a b | mul x y a b =>
    simp only [bump,Term.vars,List.mem_append] at h ⊢
    rcases h with l|l
    · obtain ⟨j,s,w⟩ := a l; exact ⟨j,.inl s,w⟩
    · obtain ⟨j,s,w⟩ := b l; exact ⟨j,.inr s,w⟩

theorem shift_support (p : PA.Form) (i : Nat) (h : i ∈ (shift p).freeVars) :
    ∃ j ∈ p.freeVars, i = 64+j := by
  induction p with
  | lt x y | eq x y =>
    simp only [shift,PA.Form.freeVars,List.mem_append] at h ⊢
    rcases h with l|l
    · obtain ⟨j,s,w⟩ := bump_support _ _ l; exact ⟨j,.inl s,w⟩
    · obtain ⟨j,s,w⟩ := bump_support _ _ l; exact ⟨j,.inr s,w⟩
  | imp p q a b =>
    simp only [shift,PA.Form.freeVars,List.mem_append] at h ⊢
    rcases h with l|l
    · obtain ⟨j,s,w⟩ := a l; exact ⟨j,.inl s,w⟩
    · obtain ⟨j,s,w⟩ := b l; exact ⟨j,.inr s,w⟩
  | neg _ a => exact a h
  | all x p a =>
    simp [shift,PA.Form.freeVars] at h ⊢
    obtain ⟨j,e,r⟩ := a h.1
    exact ⟨j,⟨e,by have := h.2; omega⟩,r⟩

def inputs := cons 0 (cons 1 (cons 2 Fin.elim0))

def eval3 (p : PR 3) : PA.Form :=
  .ex 12 (.and (.neg (.eq (.var 12) .zero)) (PA.Pred.graph p 13 inputs 12))

theorem eval3_ok (p : PR 3) (ρ : Env) :
    (eval3 p).holds ρ ↔ tri p (ρ 0) (ρ 1) (ρ 2) ≠ 0 := by
  have u : Pred.good 13 inputs := Pred.goodCons (by unfold Pred.ok; decide)
    (Pred.goodCons (by unfold Pred.ok; decide) (Pred.goodCons (by unfold Pred.ok; decide)
      (fun i => Fin.elim0 i)))
  have m (z : Nat) : Pred.val (ρ.update 12 z) inputs =
      cons (ρ 0) (cons (ρ 1) (cons (ρ 2) Fin.elim0)) := by
    rw [inputs,Pred.valCons,Pred.valCons,Pred.valCons]
    exact congrArg (fun a => cons (ρ 0) (cons (ρ 1) (cons (ρ 2) a))) (funext fun i => Fin.elim0 i)
  rw [eval3,ex_holds]
  have h (z : Nat) := Pred.graph_iff p 13 _ 12 (by decide) u
    (by unfold Pred.ok; decide) (ρ.update 12 z)
  simp only [and_holds,PA.Form.holds,Term.eval,h,m]
  change (∃ z, z ≠ 0 ∧ z = tri p (ρ 0) (ρ 1) (ρ 2)) ↔ _
  exact ⟨fun ⟨_,v,w⟩ => w ▸ v,fun v => ⟨_,v,rfl⟩⟩

theorem eval3_free {p i} (u : i ∈ (eval3 p).freeVars) : i < 3 := by
  simp [eval3,PA.Form.ex,PA.Form.and,PA.Form.freeVars,Term.vars] at u
  rcases u with ⟨e,t⟩
  obtain ⟨j,rfl⟩ := (Pred.graphFree _ _ _ _ _ e).resolve_left t
  cases j using Fin.cases with
  | zero => decide
  | succ j =>
    cases j using Fin.cases with
    | zero => decide
    | succ j =>
      cases j using Fin.cases with
      | zero => decide
      | succ i => exact Fin.elim0 i

def ports (r : PR 2) : Pin → PR 3
  | .axis => table r
  | .before => table (liftOrder r)
  | .cone => region r
  | .coeff => equalCoef

def chart (r : PR 2) (b : Bool := false) : Ports where
  rel j := shift (eval3 (ports r j))
  ordinary := b
  fresh n e j h := by
    obtain ⟨i,_,p⟩ := shift_support _ _ h
    omega
  clean n t h j := shift_safe _ n t h

theorem chart_free {r o j i} (u : i ∈ ((chart r o).rel j).freeVars) :
    i=64 ∨ i=65 ∨ i=66 := by
  obtain ⟨x,s,z⟩ := shift_support (eval3 (ports r j)) _ u
  have := eval3_free s
  omega

theorem low_eval (t : Term) (h : F.low t = true) (ρ : Env) (a b c : Nat) :
    t.eval (((ρ.update 64 a).update 65 b).update 66 c) = t.eval ρ := by
  have e : ∀ i ∈ t.vars, i < 64 := by simpa [F.low] using h
  apply agreeTerm
  intro i v
  have f := e i v
  simp [Env.update,show i≠64 by omega,show i≠65 by omega,show i≠66 by omega]

theorem at_port (p : PR 3) (r s t : Term) (ρ : Env)
    (u : F.low r = true) (v : F.low s = true) (w : F.low t = true) :
    (Port r s t (shift (eval3 p))).holds ρ ↔ tri p (r.eval ρ) (s.eval ρ) (t.eval ρ) ≠ 0 := by
  simp only [Port,ex_holds,and_holds,PA.Form.holds,low_eval _ u,low_eval _ v,low_eval _ w,
    shift_ok,eval3_ok]
  change (∃ x y z, x = r.eval ρ ∧ y = s.eval ρ ∧ z = t.eval ρ ∧ tri p x y z ≠ 0) ↔ _
  constructor
  · rintro ⟨_,_,_,rfl',s',t',h⟩; rwa [rfl',s',t'] at h
  · exact fun l => ⟨_,_,_,rfl,rfl,rfl,l⟩

theorem pin_uses {r o j u v w i}
    (h : i ∈ (base (chart r o) j u v w).freeVars) :
    i ∈ u.vars ∨ i ∈ v.vars ∨ i ∈ w.vars := by
  unfold base at h
  split at h
  · simp only [PA.Form.freeVars,List.mem_append] at h
    exact h.imp_right Or.inl
  simp [Port,PA.Form.ex,PA.Form.and,PA.Form.freeVars,Term.vars] at h
  by_cases a : i ∈ ((chart r o).rel j).freeVars
  · have := chart_free a; grind
  grind

theorem uses_ok {r o i} (p : F)
    (h : i ∈ (forget (p.read (chart r o))).freeVars) : p.uses i = true := by
  induction p with
  | pin j t u v =>
    simp only [F.read,forget_lift] at h
    simpa [F.uses,or_assoc] using pin_uses h
  | probe | eq | lt =>
    simp [F.read,forget,PA.Form.freeVars,Term.vars] at h
    simp [F.uses,h]
  | arr p q a b =>
    simp only [F.read,forget,PA.Form.freeVars,List.mem_append] at h
    simpa only [F.uses,Bool.or_eq_true] using h.imp a b
  | no p a => exact a h
  | all x p a =>
    simp [F.read,forget,PA.Form.freeVars] at h
    simp [F.uses,Ne.symm h.2]; exact a (by simpa using h.1)

theorem closed (r : PR 2) (o : Bool) (i : Nat)
    (h : i ∈ (edge (chart r o)).freeVars) : i=0 ∨ i=1 := by
  have v := uses_ok (r:=r) (o:=o) (Edge (V 0) (V 1)) h
  by_cases u : i < 10
  · have aux : ∀ k : Fin 10, (Edge (V 0) (V 1)).uses k.val = true → k.val = 0 ∨ k.val = 1 := by decide
    exact aux ⟨i,u⟩ v
  · have b (j : Nat) (h : j≤9) : i ≠ j := by omega
    simp [Edge,Good,Top,Policy,Branch,Child,Nest,Bottom,Lower,C,B,Axis,R,
      F.some,F.yes,F.either,F.uses,V,Term.vars,
      b 0 (by decide),b 1 (by decide),
      b 2 (by decide),b 3 (by decide),b 5 (by decide),b 6 (by decide),
      b 7 (by decide),b 8 (by decide),b 9 (by decide)] at v

def atCode (r : PR 2) (o : Bool) (ρ : Env) (p : F) :=
  (forget (p.read (chart r o))).holds ρ

theorem at_yes (r : PR 2) (o : Bool) (ρ : Env) (p q : F) :
    atCode r o ρ (.yes p q) ↔ atCode r o ρ p ∧ atCode r o ρ q := and_holds _ _ _
theorem at_either (r : PR 2) (o : Bool) (ρ : Env) (p q : F) :
    atCode r o ρ (.either p q) ↔ atCode r o ρ p ∨ atCode r o ρ q := by
  change (¬ atCode r o ρ p → atCode r o ρ q) ↔ _
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr h,fun h g => h.resolve_left g⟩
theorem at_arr (r : PR 2) (o : Bool) (ρ : Env) (p q : F) :
    atCode r o ρ (.arr p q) ↔ (atCode r o ρ p → atCode r o ρ q) := Iff.rfl
theorem at_all (r : PR 2) (o : Bool) (ρ : Env) (x : Nat) (p : F) :
    atCode r o ρ (.all x p) ↔ ∀ v, atCode r o (ρ.update x v) p := Iff.rfl
theorem at_some (r : PR 2) (o : Bool) (ρ : Env) (x : Nat) (p : F) :
    atCode r o ρ (.some x p) ↔ ∃ v, atCode r o (ρ.update x v) p := ex_holds _ _ _
theorem at_lt (r : PR 2) (o : Bool) (ρ : Env) (i j : Nat) :
    atCode r o ρ (.lt (V i) (V j)) ↔ ρ i < ρ j := Iff.rfl

theorem at_B (r : PR 2) (o : Bool) (ρ : Env) (i j : Nat) (ui : i < 64) (uj : j < 64) :
    atCode r o ρ (B (V i) (V j)) ↔ earlier r (ρ i) (ρ j) := by
  rw [atCode,F.read,forget_lift]
  change (Port (V i) (V j) .zero (shift (eval3 (table (liftOrder r))))).holds ρ ↔ _
  rw [at_port,evalTable,comparison]
  all_goals simp [F.low,Term.vars,Term.eval,ui,uj]

theorem at_C (r : PR 2) (o : Bool) (ρ : Env) (i j k : Nat) (ui : i < 64) (uj : j < 64) (uk : k < 64) :
    atCode r o ρ (C (V i) (V j) (V k)) ↔ agree r (ρ i) (ρ j) (ρ k) := by
  rw [atCode,F.read,forget_lift]
  change (Port (V i) (V j) (V k) (shift (eval3 (region r)))).holds ρ ↔ _
  rw [at_port,runRegion]
  all_goals simp [F.low,Term.vars,Term.eval,ui,uj,uk]

theorem at_R (r : PR 2) (o : Bool) (ρ : Env) (i j k : Nat) (ui : i < 64) (uj : j < 64) (uk : k < 64) :
    atCode r o ρ (R (V i) (V j) (V k)) ↔ Coeff.atIndex (ρ j) (ρ i) = ρ k := by
  rw [atCode,F.read,forget_lift]
  change (Port (V i) (V j) (V k) (shift (eval3 equalCoef))).holds ρ ↔ _
  rw [at_port,evalCoeff]
  all_goals simp [F.low,Term.vars,Term.eval,ui,uj,uk]

def Old (r : PR 2) (i j : Nat) := test r i j ≠ 0

def matchesAxis (r : PR 2) (o : Bool) := o = true → ∀ i j, Old r i j ↔ i < j

theorem at_A (r : PR 2) (o : Bool) (h : matchesAxis r o) (ρ : Env)
    (i j : Nat) (ui : i < 64) (uj : j < 64) :
    atCode r o ρ (Axis (V i) (V j)) ↔ Old r (ρ i) (ρ j) := by
  rw [atCode,F.read,forget_lift]
  cases o
  · change (Port (V i) (V j) .zero (shift (eval3 (table r)))).holds ρ ↔ _
    rw [at_port,evalTable]
    all_goals simp [F.low,Term.vars,Term.eval,ui,uj,Old]
  · exact (h rfl _ _).symm

end Code
end PALogic.Spec.PA.Unary.Fib
