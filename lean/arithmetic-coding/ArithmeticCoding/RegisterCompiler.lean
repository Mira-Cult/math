import ArithmeticCoding.Primitive

/-!
# Oracle primitive recursion to statically addressed bounded registers
Search terms · bounded-loop register compiler | relative primitive recursion |
addressed queries | lexical registers | staged arguments | simulation

The source extends the published PR syntax by one oracle operation.
The target is a first-order stack of statically addressed natural-number
registers. A store binds one fresh register for the body. A loop snapshots
the count, then exposes the running accumulator and zero-based index
before the saved registers. Its body cannot change the iteration bound.
-/
set_option autoImplicit false
namespace Ground
open Aperture.Bridge

inductive RPR : Nat → Type where
  | zero {n} : RPR n
  | succ : RPR 1
  | proj {n} (i : Fin n) : RPR n
  | ask : RPR 1
  | comp {n m} (f : RPR m) (args : Fin m → RPR n) : RPR n
  | recN {n} (base : RPR n) (step : RPR (n+2)) : RPR (n+1)

def RPR.eval {n} (w : RPR n) (f : Nat → Nat) (v : Fin n → Nat) : Nat :=
  match w with
  | .zero => 0
  | .succ => v 0 + 1
  | .proj i => v i
  | .ask => f (v 0)
  | .comp g args => g.eval f (fun i => (args i).eval f v)
  | .recN b s =>
    let rest := fun i => v i.succ
    Nat.rec (b.eval f rest) (fun i a => s.eval f (cons a (cons i rest))) (v 0)

def RPR.embed {n} : PR n → RPR n
  | .zero => .zero
  | .succ => .succ
  | .proj i => .proj i
  | .comp g args => .comp (embed g) fun i => embed (args i)
  | .recN b s => .recN (embed b) (embed s)

theorem RPR.embed_eval {n} (w : PR n) (f : Nat → Nat) (v : Fin n → Nat) :
    (embed w).eval f v = w.eval v := by
  induction w with
  | zero | succ | proj => rfl
  | comp g args ih ihs => simp only [embed, eval, PR.eval, ih, ihs]
  | recN b s ihb ihs => simp only [embed, eval, PR.eval, ihb, ihs]

inductive Code : Nat → Type where
  | zero {n} : Code n
  | move {n} (src : Fin n) : Code n
  | incr {n} (src : Fin n) : Code n
  | read {n} (src : Fin n) : Code n
  | store {n} (rhs : Code n) (body : Code (n+1)) : Code n
  | loop {n} (count initial : Fin n) (body : Code (n+2)) : Code n

def Code.eval {n} (c : Code n) (f : Nat → Nat) (v : Fin n → Nat) : Nat :=
  match c with
  | .zero => 0
  | .move i => v i
  | .incr i => v i + 1
  | .read i => f (v i)
  | .store a b => b.eval f (cons (a.eval f v) v)
  | .loop t z b =>
    Nat.rec (v z) (fun i a => b.eval f (cons a (cons i v))) (v t)

def Code.run {m : Type → Type} [Monad m] {n} (c : Code n)
    (read : Nat → m Nat) (v : Fin n → Nat) : m Nat :=
  match c with
  | .zero => pure 0
  | .move i => pure (v i)
  | .incr i => pure (v i + 1)
  | .read i => read (v i)
  | .store a b => a.run read v >>= fun r => b.run read (cons r v)
  | .loop t z b =>
    Nat.rec (pure (v z)) (fun i acc => acc >>= fun a =>
      b.run read (cons a (cons i v))) (v t)

theorem Code.run_sim {m : Type → Type} [Monad m] {n} (c : Code n)
    (read : Nat → m Nat) (f : Nat → Nat) (v : Fin n → Nat)
    (good : ∀ {α : Type}, m α → α → Prop)
    (hp : ∀ {α} (a : α), good (pure a) a)
    (hb : ∀ {α β} {x : m α} {a : α} {k : α → m β} {b : β},
      good x a → good (k a) b → good (x >>= k) b)
    (hr : ∀ i, good (read i) (f i)) :
    good (c.run read v) (c.eval f v) := by
  induction c with
  | zero | move | incr => exact hp _
  | read i => exact hr _
  | store a b iha ihb => exact hb (iha v) (ihb _)
  | loop t z b ih =>
    simp only [run,eval]
    generalize v t = count
    induction count with
    | zero => exact hp _
    | succ i hi => exact hb hi (ih _)

namespace Code
variable {n m : Nat}

/-- Shift a static register map past one new binding. -/
def lift (ρ : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

theorem lift_cons (ρ : Fin n → Fin m) (a : Nat) (v : Fin m → Nat) :
    cons a v ∘ lift ρ = cons a (v ∘ ρ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp [lift, cons]

def rename {n m : Nat} (c : Code n) (ρ : Fin n → Fin m) : Code m :=
  match c with
  | .zero => .zero
  | .move i => .move (ρ i)
  | .incr i => .incr (ρ i)
  | .read i => .read (ρ i)
  | .store a b => .store (a.rename ρ) (b.rename (lift ρ))
  | .loop t z b => .loop (ρ t) (ρ z) (b.rename (lift (lift ρ)))

theorem eval_rename (c : Code n) (ρ : Fin n → Fin m) (f : Nat → Nat)
    (v : Fin m → Nat) : (c.rename ρ).eval f v = c.eval f (v ∘ ρ) := by
  induction c generalizing m with
  | zero | move | incr | read => rfl
  | store a b iha ihb => simp only [rename, eval, iha, ihb, lift_cons]
  | loop t z b ih => simp only [rename, eval, ih, lift_cons, Function.comp_apply]

/-- Stage all the argument programs in increasing index order.
The compile-time continuation receives the saved input addresses and the
fresh addresses of all argument results. It leaves no functions in Code. -/
def gather : (m : Nat) → {n : Nat} → (Fin m → Code n) →
    (∀ {p}, (Fin n → Fin p) → (Fin m → Fin p) → Code p) → Code n
  | 0, _, _, k => k id Fin.elim0
  | m+1, _, args, k =>
    .store (args 0) (gather m (fun i => (args i.succ).rename Fin.succ)
      (fun ρ θ => k (ρ ∘ Fin.succ) (Fin.cases (ρ 0) θ)))

theorem eval_gather (m : Nat) (args : Fin m → Code n)
    (k : ∀ {p}, (Fin n → Fin p) → (Fin m → Fin p) → Code p)
    (f : Nat → Nat) (v : Fin n → Nat) (z : Nat)
    (hk : ∀ {p} (ρ : Fin n → Fin p) (θ : Fin m → Fin p) (w : Fin p → Nat),
      (∀ i, w (ρ i) = v i) → (∀ i, w (θ i) = (args i).eval f v) →
      (k ρ θ).eval f w = z) :
    (gather m args k).eval f v = z := by
  induction m generalizing n with
  | zero => exact hk id Fin.elim0 v (fun _ => rfl) (fun i => Fin.elim0 i)
  | succ m ih =>
    rw [gather, eval]
    apply ih
    intro p ρ θ w hρ hθ
    apply hk
    · intro i
      simpa [cons] using hρ i.succ
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hρ 0
      · have e := hθ j
        rw [eval_rename] at e
        have t : cons ((args 0).eval f v) v ∘ Fin.succ = v := by
          funext l
          simp [cons]
        simpa [t] using e

end Code

/-- The initial accumulator is fresh. In the loop body the index
and accumulator precede that register and the source input tuple. -/
def RPR.compile {n} : RPR n → Code n
  | .zero => .zero
  | .succ => .incr 0
  | .proj i => .move i
  | .ask => .read 0
  | .comp g args => Code.gather _ (fun i => (args i).compile)
      (fun _ θ => g.compile.rename θ)
  | .recN b s => .store (b.compile.rename Fin.succ)
      (.loop (Fin.succ 0) 0 (s.compile.rename
        (Code.lift (Code.lift fun i => i.succ.succ))))

theorem RPR.compile_eval {n} (w : RPR n) (f : Nat → Nat) (v : Fin n → Nat) :
    w.compile.eval f v = w.eval f v := by
  induction w with
  | zero | succ | proj | ask => rfl
  | comp g args ih ihs =>
    rw [compile, eval]
    apply Code.eval_gather
    intro p ρ θ u _ hθ
    rw [Code.eval_rename,ih]
    congr 1
    funext i
    exact (hθ i).trans (ihs i v)
  | recN b s ihb ihs =>
    simp only [compile, eval, Code.eval, Code.eval_rename, Code.lift_cons, ihb, ihs]
    simp only [cons, Function.comp_def, Fin.cases_succ, Fin.cases_zero]

namespace Code

/-- A syntactic guarantee needed when running a comparison on a
freshly supplied pair, where a further oracle request is forbidden. -/
def noRead {n : Nat} : Code n → Prop
  | .zero | .move _ | .incr _ => True
  | .read _ => False
  | .store a b => a.noRead ∧ b.noRead
  | .loop _ _ b => b.noRead

theorem noRead_rename {n m} (c : Code n) (ρ : Fin n → Fin m) (h : c.noRead) :
    (c.rename ρ).noRead := by
  induction c generalizing m with
  | zero | move | incr | read => exact h
  | store a b iha ihb => exact ⟨iha _ h.1, ihb _ h.2⟩
  | loop t z b ih => exact ih _ h

theorem noRead_gather {n} (m : Nat) (args : Fin m → Code n)
    (k : ∀ {p}, (Fin n → Fin p) → (Fin m → Fin p) → Code p)
    (ha : ∀ i, (args i).noRead)
    (hk : ∀ {p} (ρ : Fin n → Fin p) (θ : Fin m → Fin p), (k ρ θ).noRead) :
    (gather m args k).noRead := by
  induction m generalizing n with
  | zero => exact hk _ _
  | succ m ih =>
    rw [gather, noRead]
    refine ⟨ha 0, ih _ _ ?_ ?_⟩
    · intro i
      exact noRead_rename _ _ (ha i.succ)
    · intro p ρ θ
      exact hk _ _

theorem run_noRead {m : Type → Type} [Monad m] [LawfulMonad m] {n}
    (c : Code n) (h : c.noRead) (read : Nat → m Nat) (f : Nat → Nat)
    (v : Fin n → Nat) : c.run read v = pure (c.eval f v) := by
  induction c with
  | zero | move | incr => rfl
  | read i => exact False.elim h
  | store a b iha ihb => simp only [run, eval, iha h.1, pure_bind, ihb h.2]
  | loop t z b ih =>
    simp only [run, eval]
    generalize v t = count
    induction count with
    | zero => rfl
    | succ i hi =>
      simp only [hi, pure_bind]
      exact ih h _

end Code

theorem RPR.embed_noRead {n} (w : PR n) : (RPR.embed w).compile.noRead := by
  induction w with
  | zero | succ | proj => trivial
  | comp g args ih ihs =>
    rw [embed, compile]
    apply Code.noRead_gather _ _ _ ihs
    intro p ρ θ
    exact Code.noRead_rename _ _ ih
  | recN b s ihb ihs =>
    rw [embed, compile, Code.noRead, Code.noRead]
    exact ⟨Code.noRead_rename _ _ ihb, Code.noRead_rename _ _ ihs⟩

theorem RPR.run_embed {m : Type → Type} [Monad m] [LawfulMonad m] {n}
    (w : PR n) (read : Nat → m Nat) (v : Fin n → Nat) :
    (RPR.embed w).compile.run read v = pure (w.eval v) := by
  rw [Code.run_noRead _ (embed_noRead w) read (fun _ => 0), compile_eval, embed_eval]

section Effects
variable {M : Type → Type} [Monad M]

/-- Evaluate arguments from left to right, threading all read effects.
The continuation formulation needs no commutativity or monad laws. -/
def RPR.collect : (m : Nat) → (Fin m → M Nat) → ((Fin m → Nat) → M Nat) → M Nat
  | 0, _, k => k Fin.elim0
  | m+1, args, k =>
    args 0 >>= fun a => collect m (fun i => args i.succ) (fun t => k (cons a t))

/-- Source computation, with an explicit convention for the order of requests. -/
def RPR.run {n} (w : RPR n) (read : Nat → M Nat) (v : Fin n → Nat) : M Nat :=
  match w with
  | .zero => pure 0
  | .succ => pure (v 0 + 1)
  | .proj i => pure (v i)
  | .ask => read (v 0)
  | .comp g args => collect _ (fun i => (args i).run read v) (g.run read)
  | .recN b s =>
    let rest := fun i => v i.succ
    b.run read rest >>= fun a₀ =>
      Nat.rec (pure a₀) (fun i acc => acc >>= fun a =>
        s.run read (cons a (cons i rest))) (v 0)

namespace Code

theorem run_rename {n m} (c : Code n) (ρ : Fin n → Fin m) (read : Nat → M Nat)
    (v : Fin m → Nat) : (c.rename ρ).run read v = c.run read (v ∘ ρ) := by
  induction c generalizing m with
  | zero | move | incr | read => rfl
  | store a b iha ihb => simp only [rename, run, iha, ihb, lift_cons]
  | loop t z b ih => simp only [rename, run, ih, lift_cons, Function.comp_apply]

theorem run_gather {n} (m : Nat) (args : Fin m → Code n)
    (k : ∀ {p}, (Fin n → Fin p) → (Fin m → Fin p) → Code p)
    (read : Nat → M Nat) (v : Fin n → Nat) (finish : (Fin m → Nat) → M Nat)
    (hk : ∀ {p} (ρ : Fin n → Fin p) (θ : Fin m → Fin p) (w : Fin p → Nat),
      (∀ i, w (ρ i) = v i) → (k ρ θ).run read w = finish (w ∘ θ)) :
    (gather m args k).run read v =
      RPR.collect m (fun i => (args i).run read v) finish := by
  induction m generalizing n with
  | zero =>
    rw [gather, RPR.collect, hk id Fin.elim0 v (fun _ => rfl)]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    rw [gather, run, RPR.collect]
    congr 1
    funext a
    have t : cons a v ∘ Fin.succ = v := by
      funext l
      simp [cons]
    rw [ih _ _ (cons a v) (fun tail => finish (cons a tail))]
    · simp only [run_rename,t]
    · intro p ρ θ w hρ
      rw [hk _ _ _ (fun i => by simpa [cons] using hρ i.succ)]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hρ 0
      · simp [cons]

end Code

/-- Preserves the computation itself for every monadic read implementation.
This includes logging the request sequence and aborting on first failure. -/
theorem RPR.compile_run {n} (w : RPR n) (read : Nat → M Nat) (v : Fin n → Nat) :
    w.compile.run read v = w.run read v := by
  induction w with
  | zero | succ | proj | ask => rfl
  | comp g args ih ihs =>
    rw [compile, run, Code.run_gather _ _ _ read v (g.run read)]
    · simp only [ihs]
    · intro p ρ θ u _
      rw [Code.run_rename,ih]
  | recN b s ihb ihs =>
    simp only [compile, run, Code.run, Code.run_rename, Code.lift_cons, ihb, ihs]
    simp only [cons, Function.comp_def, Fin.cases_succ, Fin.cases_zero]

end Effects

/-- Discarding an argument preserves the pure numerical answer here
but removes a real request. A read service that aborts exposes the
difference even for closed terms. -/
theorem RPR.extensional_not_operational :
    ∃ u v : RPR 0,
      (∀ f, u.eval f Fin.elim0 = v.eval f Fin.elim0) ∧
      u.compile.run (fun _ => (none : Option Nat)) Fin.elim0 = some 0 ∧
      v.compile.run (fun _ => (none : Option Nat)) Fin.elim0 = none := by
  let request : RPR 0 := .comp .ask (fun _ => .zero)
  refine ⟨.zero, .comp (.zero : RPR 1) (fun _ => request), fun _ => rfl, rfl, ?_⟩
  rw [RPR.compile_run]
  rfl

end Ground
