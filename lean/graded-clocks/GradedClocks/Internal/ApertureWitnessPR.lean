import GradedClocks.Internal.ApertureOracleStream
import GradedClocks.Internal.AperturePR

/-! Compilation of arbitrary finite PR syntax at actual ANF Oracle.Check.
No evaluation, witness search or normalization is needed to emit a term.
All numerical parameters may be sparse, repeated or reordered slots. -/
namespace Aperture.Bridge.Arith
open Pure.Oracle Descent
open Aperture.Pure (extend)
abbrev N := Syntax.Proper.ground
abbrev Slots (n : Nat) := Fin n → Nat
abbrev NatFlow (Γ : List Syntax.Proper) {n} (v : Slots n) :=
  ∀ i, Γ[v i]? = some N
abbrev Values (ρ : Pure.Oracle.Env) {n} (v xs : Slots n) := ∀ i, ρ (v i) = .num (xs i)

variable {n : Nat}

-- Last argument first: after all m binds, argument i is in slot i.
def fill : (m : Nat) → (Fin m → Slots n → E) → Slots n → E → E
  | 0, _, _, b => b
  | m+1, ps, v, b => fill m (fun i => ps i.succ) v
      (.bind (ps 0 fun i => v i + m) b)

def vector : (m : Nat) → Slots m → Pure.Oracle.Env → Pure.Oracle.Env
  | 0, _, ρ => ρ
  | m+1, xs, ρ => extend (.num (xs 0)) (vector m (fun i => xs i.succ) ρ)

theorem earlier (m : Nat) (xs : Slots m) (ρ i) : vector m xs ρ (i + m) = ρ i := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih (fun j => xs j.succ)

theorem added (m : Nat) (xs : Slots m) (ρ) :
    Values (vector m xs ρ) Fin.val xs := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => xs j.succ) i

theorem oldTy (m : Nat) (Γ : List Syntax.Proper) (i : Nat) :
    (List.replicate m N ++ Γ)[i+m]? = Γ[i]? := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem newTy (m : Nat) (Γ : List Syntax.Proper) :
    NatFlow (List.replicate m N ++ Γ) (n := m) Fin.val := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

def fillChecked (m) (ps : Fin m → Slots n → E) (Γ) (v : Slots n) (b)
    (hv : NatFlow Γ v)
    (hp : ∀ j Γ' v', NatFlow Γ' v' → Check Γ' (ps j v') N)
    (hb : Check (List.replicate m N ++ Γ) b N) :
    Check Γ (fill m ps v b) N := by
  induction m generalizing b with
  | zero => exact hb
  | succ m ih =>
    exact ih (fun i => ps i.succ) _ (fun i => hp i.succ)
      (.bind (hp 0 _ (fun i => v i + m) (fun i => (oldTy m _ _).trans (hv i))) hb)

theorem fillRun (g : Stream) (m) (ps : Fin m → Slots n → E) (ρ) (v vs : Slots n) (b z)
    (xs : Slots m)
    (hp : ∀ j σ w, Values σ w vs →
      Run g (.run (ps j w) σ) (.num (xs j)))
    (hv : Values ρ v vs)
    (hb : Run g (.run b (vector m xs ρ)) z) :
    Run g (.run (fill m ps v b) ρ) z := by
  induction m generalizing b with
  | zero => exact hb
  | succ m ih =>
    exact ih (fun i => ps i.succ) _ (fun i => xs i.succ) (fun i => hp i.succ)
      (.bind (hp 0 _ (fun i => v i + m) (fun i => (earlier m _ _ _).trans (hv i))) hb)

def params (v : Slots (n+1)) : Slots n := fun i => v i.succ
def bodySlots (v : Slots (n+1)) : Slots (n+2) :=
  cons 0 (cons 1 (fun i => v i.succ + 3))

def emit : {n : Nat} → PR n → Slots n → E
  | _, .zero, _ => .zero
  | _, .succ, v => .succ (v 0)
  | _, .proj i, v => .ret (v i)
  | _, .comp (m := m) f gs, v => fill m (fun i => emit (gs i)) v (emit f Fin.val)
  | _, .recN b s, v => .bind (emit b (params v))
      (.bind (.lam (.lam (emit s (bodySlots v)))) (.recN 1 0 (v 0 + 2)))

theorem bodyTy {Γ} {v : Slots (n+1)} (h : NatFlow Γ v) :
    NatFlow (N::N::N::Γ) (bodySlots v) := by
  intro i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun k => h k.succ) j

theorem bodyValues {ρ} {v xs : Slots (n+1)} (h : Values ρ v xs) (r i z) :
    Values (extend (.num r) (extend (.num i) (extend (.num z) ρ))) (bodySlots v)
      (cons r (cons i (params xs))) := by
  intro j
  refine Fin.cases rfl (fun j => ?_) j
  exact Fin.cases rfl (fun k => h k.succ) j

abbrev method := Syntax.Proper.arr N (.arr N N)

def checked : {n : Nat} → (p : PR n) → (Γ : List Syntax.Proper) →
    (v : Slots n) → NatFlow Γ v → Check Γ (emit p v) N
  | _, .zero, _, _, _ => .zero
  | _, .succ, _, _, h => .succ (h 0)
  | _, .proj i, _, _, h => .ret (h i)
  | _, .comp (m := m) f gs, Γ, v, h =>
    fillChecked m (fun i => emit (gs i)) Γ v _ h
      (fun i => checked (gs i)) (checked f _ Fin.val (newTy _ _))
  | _, .recN b s, Γ, v, h =>
    .bind (checked b Γ (params v) (fun i => h i.succ))
      (.bind (a := method) (.lam (.lam (checked s _ (bodySlots v) (bodyTy h))))
        (.recN rfl rfl (h 0)))

theorem loop (g : Stream) (ρ : Pure.Oracle.Env) (b : E) (z : Nat)
    (f : Nat → Nat → Nat) (h : ∀ i a,
      Run g (.run b (extend (.num a) (extend (.num i) ρ))) (.num (f i a))) (n : Nat) :
    Run g (.iter (.num z) (.clos (.lam b) ρ) n) (.num (Nat.rec z f n)) := by
  induction n with
  | zero => exact .base
  | succ i ih => exact .step ih (.advance (.beta .lam) (.beta (h i _)))

theorem run (g : Stream) (p : PR n) (ρ) (v xs : Slots n) (h : Values ρ v xs) :
    Run g (.run (emit p v) ρ) (.num (p.eval xs)) := by
  induction p generalizing ρ with
  | zero => exact .zero
  | succ => exact .succ (h 0)
  | proj i => rw [PR.eval, ← h i]; exact .ret
  | @comp n m f gs hf hg =>
    exact fillRun g m (fun i => emit (gs i)) ρ v xs _ _
      (fun i => (gs i).eval xs) (fun i σ w => hg i σ w xs)
      h (hf _ Fin.val _ (added _ _ _))
  | recN b s hb hs =>
    apply Run.bind (hb ρ (params v) (params xs) (fun i => h i.succ))
    apply Run.bind Run.lam
    refine .recN (n := xs 0) (h 0) ?_
    exact loop g (extend (.num (b.eval (params xs))) ρ) (emit s (bodySlots v))
      (b.eval (params xs)) (fun i r => s.eval (cons r (cons i (params xs))))
      (fun i r => hs _ (bodySlots v) _ (bodyValues h r i _)) (xs 0)

-- Exact count of constructors in the output syntax tree. Slot
-- indices are labels, not unary data, and this is not running time.
def nodes : E → Nat
  | .lam b => nodes b + 1
  | .bind a b => nodes a + nodes b + 1
  | _ => 1

def total : (m : Nat) → Slots m → Nat
  | 0, _ => 0
  | m+1, f => f 0 + total m (fun i => f i.succ)

def budget : {n : Nat} → PR n → Nat
  | _, .comp (m := m) f gs => budget f + total m (fun i => budget (gs i) + 1)
  | _, .recN b s => budget b + budget s + 5
  | _, _ => 1

theorem fillNodes (m) (ps : Fin m → Slots n → E) (v : Slots n) (b)
    (cost : Slots m) (hp : ∀ i w, nodes (ps i w) = cost i) :
    nodes (fill m ps v b) = nodes b + total m (fun i => cost i + 1) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [fill,ih (fun i => ps i.succ) _ (fun i => cost i.succ) (fun i => hp i.succ),
      total,nodes,hp]
    omega

theorem count (p : PR n) (v) : nodes (emit p v) = budget p := by
  induction p with
  | zero | succ | proj => rfl
  | recN b s hb hs =>
    simp only [emit,budget,nodes,hb,hs]
    omega
  | @comp n m f gs hf hg =>
    rw [emit,fillNodes _ _ _ _ _ hg,hf,budget]

end Aperture.Bridge.Arith
