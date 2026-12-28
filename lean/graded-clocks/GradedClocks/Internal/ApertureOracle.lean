import GradedClocks.Internal.ApertureOnlineSeed
import GradedClocks.Internal.ApertureChurch

/-! Oracle-using source after naming operands in left-to-right CBV order.
Bind introduces one variable. The only free variable at launch is the
numerical oracle. Type abstraction and specialization erase. -/
namespace Aperture.Pure.Oracle
open Online

inductive E where
  | ret (i : Nat)
  | lam (body : E)
  | zero
  | succ (i : Nat)
  | call (f a : Nat)
  | bind (m b : E)
  | recN (z h n : Nat)

inductive Data where
  | free (i : Nat)
  | num (i : Nat)
  | oracle
  | clos (body : E) (env : Nat → Data)

abbrev Env := Nat → Data

inductive Dialogue where
  | leaf (x : Data)
  | read (i : Nat) (k : Nat → Dialogue)

inductive Has (x : Data) : Dialogue → Prop where
  | here : Has x (.leaf x)
  | next {i k j} : Has x (k j) → Has x (.read i k)

def join : Dialogue → (Data → Dialogue) → Dialogue
  | .leaf x, k => k x
  | .read i f, k => .read i (fun j => join (f j) k)

theorem hasJoin {x y t k} (h : Has x t) (g : Has y (k x)) : Has y (join t k) := by
  induction h with
  | here => exact g
  | next _ ih => exact .next ih

inductive Job where
  | run (m : E) (ρ : Env)
  | invoke (f a : Data)
  | iter (z h : Data) (n : Nat)
  | advance (h : Data) (i : Nat) (a : Data)

inductive Eval : Job → Dialogue → Prop where
  | ret {i} {ρ : Env} : Eval (.run (.ret i) ρ) (.leaf (ρ i))
  | lam {m ρ} : Eval (.run (.lam m) ρ) (.leaf (.clos m ρ))
  | zero {ρ} : Eval (.run .zero ρ) (.leaf (.num 0))
  | succ {i n} {ρ : Env} : ρ i = .num n → Eval (.run (.succ i) ρ) (.leaf (.num (n+1)))
  | call {i j t} {ρ : Env} :
      Eval (.invoke (ρ i) (ρ j)) t → Eval (.run (.call i j) ρ) t
  | bind {m b ρ t k} : Eval (.run m ρ) t →
      (∀ x, Has x t → Eval (.run b (extend x ρ)) (k x)) →
      Eval (.run (.bind m b) ρ) (join t k)
  | recN {i j l n t} {ρ : Env} : ρ l = .num n →
      Eval (.iter (ρ i) (ρ j) n) t → Eval (.run (.recN i j l) ρ) t
  | beta {b ρ x t} : Eval (.run b (extend x ρ)) t → Eval (.invoke (.clos b ρ) x) t
  | read {i} : Eval (.invoke .oracle (.num i)) (.read i (fun j => .leaf (.num j)))
  | base {z h} : Eval (.iter z h 0) (.leaf z)
  | step {z h n t k} : Eval (.iter z h n) t →
      (∀ a, Has a t → Eval (.advance h n a) (k a)) →
      Eval (.iter z h (n+1)) (join t k)
  | advance {h n a t k} : Eval (.invoke h (.num n)) t →
      (∀ f, Has f t → Eval (.invoke f a) (k f)) →
      Eval (.advance h n a) (join t k)

def result : Addressed.Query → Dialogue
  | .answer i => .leaf (.num i)
  | .read i k => .read i (fun j => result (k j))

def initial : Env := extend .oracle Data.free

-- λx σ k. k x σ
def pureK : S := .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1))))

-- λp f σ k. p σ (λx τ. f x τ k)
def bindK : S := .lam (.lam (.lam (.lam
  (.app (.app (.var 3) (.var 1))
    (.lam (.lam (.app (.app (.app (.var 4) (.var 1)) (.var 0)) (.var 2))))))))

def seq (p f : S) := S.app (.app bindK p) f

-- The iterator carries the index and a suspended computation.
-- λi p k. k i p
def pairK := Online.mk

-- λa. bind (h i) (λg. g a), with i at 1 and h at 5 outside.
def advanceBody : S :=
  (seq (.app (.var 6) (.var 2)) (.lam (.app (.var 0) (.var 1))))

def advance := S.lam advanceBody

-- λw k. w (λi p. k (succ i) (bind p advance))
def stepK : S := .lam (.lam (.app (.var 1)
  (.lam (.lam (.app (.app (.var 2) (.app Online.succ (.var 1))) (seq (.var 0) advance))))))

-- λz h n. (n step (pair 0 (ret z))) (λi p. p)
def recK : S := .lam (.lam (.lam (.app
  (.app (.app (.var 0) stepK) (.app (.app pairK Online.zero) (.app pureK (.var 2))))
  (.lam (.lam (.var 0))))))

def compile : E → S
  | .ret i => .app pureK (.var i)
  | .zero => .app pureK Online.zero
  | .lam b => .app pureK (.lam (compile b))
  | .succ i => .app pureK (.app Online.succ (.var i))
  | .call f a => .app (.var f) (.var a)
  | .bind m b => seq (compile m) (.lam (compile b))
  | .recN z h n => .app (.app (.app recK (.var z)) (.var h)) (.var n)

end Aperture.Pure.Oracle
