import SourceProofTransport.Calculus.GentzenStockCutWorldTemplate

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote
open Aperture.Pure.Oracle (E Data Job Run)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)
open Aperture.Gentzen.FiniteSponsor

inductive Mark where
  | tick
  | read (address reply : Nat)
  deriving Inhabited, DecidableEq

/-- The exact selected semantic derivation. Mark.order is root-first
for a constructor, followed by its actual children left-to-right. -/
inductive Actual (g : Stream) : Job → Data → List Mark → Prop where
  | ret {i ρ} : Actual g (.run (.ret i) ρ) (ρ i) [.tick]
  | lam {b ρ} : Actual g (.run (.lam b) ρ) (.clos b ρ) [.tick]
  | zero {ρ} : Actual g (.run .zero ρ) (.num 0) [.tick]
  | succ {i n ρ} : ρ i = .num n → Actual g (.run (.succ i) ρ) (.num (n+1)) [.tick]
  | call {i j ρ x p} : Actual g (.invoke (ρ i) (ρ j)) x p →
      Actual g (.run (.call i j) ρ) x (.tick::p)
  | beta {b ρ x y p} : Actual g (.run b (extend x ρ)) y p →
      Actual g (.invoke (.clos b ρ) x) y (.tick::p)
  | bind {m b ρ x y p q} : Actual g (.run m ρ) x p →
      Actual g (.run b (extend x ρ)) y q →
      Actual g (.run (.bind m b) ρ) y (.tick::(p++q))
  | read {i} : Actual g (.invoke .oracle (.num i)) (.num (g i)) [.read i (g i)]
  | base {z h} : Actual g (.iter z h 0) z [.tick]
  | step {z h n x y p q} : Actual g (.iter z h n) x p →
      Actual g (.advance h n x) y q → Actual g (.iter z h (n+1)) y (.tick::(p++q))
  | advance {h n a f y p q} : Actual g (.invoke h (.num n)) f p →
      Actual g (.invoke f a) y q → Actual g (.advance h n a) y (.tick::(p++q))
  | recN {i j l n y ρ p} : ρ l = .num n → Actual g (.iter (ρ i) (ρ j) n) y p →
      Actual g (.run (.recN i j l) ρ) y (.tick::p)

theorem Actual.erases {g j x p} (h : Actual g j x p) : Run g j x := by
  induction h with
  | ret => exact .ret
  | lam => exact .lam
  | zero => exact .zero
  | succ h => exact .succ h
  | call _ ih => exact .call ih
  | beta _ ih => exact .beta ih
  | bind _ _ ih jh => exact .bind ih jh
  | read => exact .read
  | base => exact .base
  | step _ _ ih jh => exact .step ih jh
  | advance _ _ ih jh => exact .advance ih jh
  | recN h _ ih => exact .recN h ih

/-- The plan carries only data already returned along this path.
The branch is built only after reading its actual Nat argument. -/
inductive Plan (α : Type) : Type where
  | done (x : α)
  | tick (rest : Plan α)
  | ask (address : Nat) (continues : Nat → Plan α)

def Plan.bind {α β : Type} (p : Plan α) (f : α → Plan β) : Plan β :=
  match p with
  | .done x => f x
  | .tick r => .tick (r.bind f)
  | .ask i k => .ask i (fun n => (k n).bind f)

def Plan.result {α : Type} (g : Stream) : Plan α → α
  | .done x => x
  | .tick r => r.result g
  | .ask i k => (k (g i)).result g

def Plan.trace {α : Type} (g : Stream) : Plan α → List Mark
  | .done _ => []
  | .tick r => .tick :: r.trace g
  | .ask i k => .read i (g i) :: (k (g i)).trace g

theorem Plan.result_bind {α β : Type} (p : Plan α) (f : α → Plan β) (g : Stream) :
    (p.bind f).result g = (f (p.result g)).result g := by
  induction p with
  | done => rfl
  | tick _ ih => exact ih
  | ask i _ ih => exact ih (g i)

theorem Plan.trace_bind {α β : Type} (p : Plan α) (f : α → Plan β) (g : Stream) :
    (p.bind f).trace g = p.trace g ++ (f (p.result g)).trace g := by
  induction p with
  | done => rfl
  | tick _ ih => simp only [Plan.bind,Plan.trace,Plan.result,List.cons_append,ih]
  | ask i _ ih => simp only [Plan.bind,Plan.trace,Plan.result,List.cons_append,ih (g i)]

inductive Depth {α : Type} : Nat → Plan α → Prop where
  | done {h x} : Depth h (.done x)
  | tick {h r} : Depth h r → Depth h (.tick r)
  | ask {h i k} : (∀ n, Depth h (k n)) → Depth (h+1) (.ask i k)

theorem Depth.weaken {α : Type} {p : Plan α} {h m} (d : Depth h p) (le : h ≤ m) :
    Depth m p := by
  induction d generalizing m with
  | done => exact .done
  | tick _ ih => exact .tick (ih le)
  | ask _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .ask (fun n => ih n (Nat.le_of_succ_le_succ le))

theorem Depth.bind {α β : Type} {p : Plan α} {f : α → Plan β} {h m}
    (root : Depth h p) (rest : ∀ x, Depth m (f x)) :
    Depth (m+h) (p.bind f) := by
  induction root with
  | done => exact (rest _).weaken (Nat.le_add_right _ _)
  | tick _ ih => exact .tick ih
  | ask _ ih => exact .ask ih

def Plan.front {α : Type} : Plan α → Nat
  | .done _ | .ask _ _ => 0
  | .tick r => r.front+1

def rank {α : Type} (p : Nat × Plan α) : Counts 2 := twoLevel p.1 p.2.front

inductive Advance {α : Type} (g : Stream) : (Nat × Plan α) → (Nat × Plan α) → Prop where
  | quiet {h r} : Advance g (h,r) (h,.tick r)
  | reply {h i k} : Advance g (h,k (g i)) (h+1,.ask i k)

theorem Advance.pays {α : Type} {g} {a b : Nat × Plan α} (edge : Advance g a b) :
    Replacement (rank a) (rank b) := by
  cases edge with
  | quiet => exact .keep (.mark (Nat.lt_succ_self _))
  | reply => exact .mark (Nat.lt_succ_self _)

theorem planWellFounded (g : Stream) (α : Type) : WellFounded (Advance (α:=α) g) :=
  Subrelation.wf (fun {_ _} h => replacementDrops h.pays) (InvImage.wf rank (coefficientWF 2))

/-- Data-carrying candidates keep the selected return available as
proof data; this is not a Nat upper bound over all possible replies. -/
structure Clocked (j : Job) (P : Data → Type) (h : Nat) where
  plan : Plan ((x : Data) × P x)
  span : Depth h plan
  sound : ∀ g, Actual g j (plan.result g).1 (plan.trace g)

abbrev Inv (P Q : Data → Type) (h : Nat) (f : Data) :=
  ∀ x, P x → Clocked (.invoke f x) Q h

def Clocked.pass {j P Q h} (p : Clocked j P h) (f : ∀ x, P x → Q x) :
    Clocked j Q h where
  plan := p.plan.bind (fun x => .done ⟨x.1,f x.1 x.2⟩)
  span := by
    simpa only [Nat.zero_add] using (p.span.bind (m:=0)
      (f:=fun x => .done (⟨x.1,f x.1 x.2⟩ : (y : Data) × Q y)) (fun _ => .done))
  sound g := by
    rw [Plan.result_bind,Plan.trace_bind]
    simpa [Plan.result,Plan.trace] using p.sound g

def Clocked.changeJob {j l P h} (p : Clocked j P h)
    (changeOne : ∀ {g x t}, Actual g j x t → Actual g l x (.tick::t)) :
    Clocked l P h where
  plan := .tick p.plan
  span := .tick p.span
  sound g := changeOne (p.sound g)

def Clocked.combine {j l P Q h m} {after : Data → Job} (p : Clocked j P h)
    (next : ∀ x, P x → Clocked (after x) Q m)
    (form : ∀ {g x y a b}, Actual g j x a → Actual g (after x) y b →
      Actual g l y (.tick::(a++b))) :
    Clocked l Q (m+h) where
  plan := .tick (p.plan.bind (fun x => (next x.1 x.2).plan))
  span := .tick (p.span.bind (fun x => (next x.1 x.2).span))
  sound g := by
    simp only [Plan.result,Plan.trace,Plan.result_bind,Plan.trace_bind]
    exact form (p.sound g) ((next (p.plan.result g).1 (p.plan.result g).2).sound g)

def Clocked.bindE {m b ρ P Q h r} (p : Clocked (.run m ρ) P h)
    (next : ∀ x, P x → Clocked (.run b (extend x ρ)) Q r) :
    Clocked (.run (.bind m b) ρ) Q (r+h) := p.combine next Actual.bind

def Clocked.value {j P x} (px : P x) (run : ∀ g, Actual g j x [.tick]) :
    Clocked j P 0 :=
  ⟨.tick (.done ⟨x,px⟩),.tick .done,run⟩

def Clocked.read (i : Nat) : Clocked (.invoke .oracle (.num i))
    (fun x => {n : Nat // x = .num n}) 1 :=
  ⟨.ask i (fun n => .done ⟨.num n,⟨n,rfl⟩⟩),.ask (fun _ => .done),fun _ => .read⟩

#print axioms Actual.erases
#print axioms planWellFounded
#print axioms Clocked.combine
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote
