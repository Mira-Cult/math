import SourceProofTransport.Calculus.GentzenOrdinalTemplateBridge

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote
open Aperture.Pure.Oracle (E Data Job)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)

/-- A countable well-founded rank expression, not a decidable normal
form. In ordinals, limitStep k denotes sup_n(k n + 1). -/
inductive RankExpr : Type where
  | zero
  | successor (old : RankExpr)
  | limitStep (family : Nat → RankExpr)

inductive RankEdge : RankExpr → RankExpr → Prop where
  | successor {a} : RankEdge a (.successor a)
  | selected {f} (n : Nat) : RankEdge (f n) (.limitStep f)

theorem exactRankEdgeWF : WellFounded RankEdge := by
  constructor
  intro r
  induction r with
  | zero =>
    constructor
    intro a e
    cases e
  | successor a ih =>
    constructor
    intro b e
    cases e
    exact ih
  | limitStep f ih =>
    constructor
    intro b e
    cases e with
    | selected n => exact ih n

def Plan.rankExpr {α : Type} : Plan α → RankExpr
  | .done _ => .zero
  | .tick p => .successor p.rankExpr
  | .ask _ k => .limitStep (fun n => (k n).rankExpr)

inductive TreeAdvance {α : Type} (g : Stream) : Plan α → Plan α → Prop where
  | tick {k} : TreeAdvance g k (.tick k)
  | asked {i k} : TreeAdvance g (k (g i)) (.ask i k)

theorem TreeAdvance.pays {α : Type} {g} {a b : Plan α} (h : TreeAdvance g a b) :
    RankEdge a.rankExpr b.rankExpr := by
  cases h with
  | tick => exact .successor
  | @asked i k =>
    simpa only [Plan.rankExpr] using (RankEdge.selected (f:=fun n => (k n).rankExpr) (g i))

theorem planTreeWF (g : Stream) (α : Type) : WellFounded (TreeAdvance (α:=α) g) :=
  Subrelation.wf (fun {_ _} h => h.pays) (InvImage.wf Plan.rankExpr exactRankEdgeWF)

/-- Abstract reading in a genuine ordinal model. In particular the
countable operation is sup of successors, not max or a symbolic
comparison between two arbitrary callback functions. -/
structure RankInterpretation where
  Ord : Type
  lt : Ord → Ord → Prop
  zero : Ord
  successor : Ord → Ord
  lim : (Nat → Ord) → Ord
  strictlySuccessor : ∀ a, lt a (successor a)
  strictlySelected : ∀ f n, lt (f n) (lim f)

def RankExpr.interpret (M : RankInterpretation) : RankExpr → M.Ord
  | .zero => M.zero
  | .successor a => M.successor (a.interpret M)
  | .limitStep f => M.lim (fun n => (f n).interpret M)

theorem RankEdge.sound (M : RankInterpretation) {a b} (h : RankEdge a b) :
    M.lt (a.interpret M) (b.interpret M) := by
  cases h with
  | successor => exact M.strictlySuccessor _
  | @selected f i =>
    simpa only [RankExpr.interpret] using (M.strictlySelected (fun n => (f n).interpret M) i)

/-- No uniform depth requirement: the actual E job gives the entire
data-carrying plan with structural countable branches. The pure
activation interpretation does not infer origin from equal payload. -/
structure Online (j : Job) (P : Data → Type) where
  plan : Plan ((x : Data) × P x)
  sound : ∀ g, Actual g j (plan.result g).1 (plan.trace g)

abbrev Invω (P Q : Data → Type) (v : Data) :=
  ∀ x, P x → Online (.invoke v x) Q

def Clocked.forgetDepth {j P h} (old : Clocked j P h) : Online j P :=
  ⟨old.plan,old.sound⟩

def Online.reindex {j l P} (eq : j = l) (p : Online j P) : Online l P :=
  ⟨p.plan, fun g => eq ▸ p.sound g⟩

def Online.pass {j P Q} (p : Online j P) (f : ∀ x, P x → Q x) : Online j Q where
  plan := p.plan.bind (fun x => .done ⟨x.1, f x.1 x.2⟩)
  sound g := by
    rw [Plan.result_bind,Plan.trace_bind]
    simpa [Plan.result,Plan.trace] using p.sound g

def Online.parent {j l P} (p : Online j P)
    (edge : ∀ {g x t}, Actual g j x t → Actual g l x (.tick::t)) :
    Online l P :=
  ⟨.tick p.plan,fun g => edge (p.sound g)⟩

def Online.combine {j l P Q} {after : Data → Job} (p : Online j P)
    (next : ∀ x, P x → Online (after x) Q)
    (form : ∀ {g x y a b}, Actual g j x a → Actual g (after x) y b →
      Actual g l y (.tick::(a++b))) : Online l Q where
  plan := .tick (p.plan.bind (fun x => (next x.1 x.2).plan))
  sound g := by
    simp only [Plan.result,Plan.trace,Plan.result_bind,Plan.trace_bind]
    exact form (p.sound g) ((next (p.plan.result g).1 (p.plan.result g).2).sound g)

def Online.bindE {m b ρ P Q} (p : Online (.run m ρ) P)
    (next : ∀ x, P x → Online (.run b (extend x ρ)) Q) :
    Online (.run (.bind m b) ρ) Q := p.combine next Actual.bind

def Online.value {j P x} (px : P x) (r : ∀ g, Actual g j x [.tick]) : Online j P :=
  (Clocked.value px r).forgetDepth

def Online.read (i : Nat) : Online (.invoke .oracle (.num i)) (fun x => {n : Nat // x = .num n}) :=
  (Clocked.read i).forgetDepth

def Online.iterate {P : Data → Type} {z h : Data} (start : P z)
    (step : ∀ i, Online (.invoke h (.num i)) (fun x => Invω P P x)) :
    (n : Nat) → Online (.iter z h n) P
  | 0 => Online.value start (fun _ => .base)
  | n+1 => (Online.iterate start step n).combine
    (fun x px => (step n).combine (fun _f hf => hf x px) Actual.advance) Actual.step

/-- Sequence reuses the previously constructed plan, and therefore its
countable branch order. In any ordinal model that supplies continuous
left addition, a uniform later allowance gamma proves an upper
bound gamma + rank(first); no commutation of ordinal sums is used. -/
theorem boundBind {α β : Type} (M : RankInterpretation) (le : M.Ord → M.Ord → Prop)
    (plus : M.Ord → M.Ord → M.Ord)
    (base : ∀ a, plus a M.zero = a)
    (succ : ∀ a b, plus a (M.successor b) = M.successor (plus a b))
    (lim : ∀ a f, plus a (M.lim f) = M.lim (fun k => plus a (f k)))
    (monotoneSucc : ∀ {a b}, le a b → le (M.successor a) (M.successor b))
    (monotoneLim : ∀ {a b : Nat → M.Ord}, (∀ n, le (a n) (b n)) → le (M.lim a) (M.lim b))
    (γ : M.Ord) (p : Plan α) (f : α → Plan β)
    (future : ∀ x, le ((f x).rankExpr.interpret M) γ) :
    le ((p.bind f).rankExpr.interpret M) (plus γ (p.rankExpr.interpret M)) := by
  induction p with
  | done x =>
    simpa only [Plan.bind,Plan.rankExpr,RankExpr.interpret,base] using future x
  | tick p ih =>
    simp only [Plan.bind,Plan.rankExpr,RankExpr.interpret,succ]
    exact monotoneSucc ih
  | ask i k ih =>
    simp only [Plan.bind,Plan.rankExpr,RankExpr.interpret,lim]
    exact monotoneLim ih

#print axioms planTreeWF
#print axioms RankEdge.sound
#print axioms boundBind
#print axioms Online.iterate
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote
