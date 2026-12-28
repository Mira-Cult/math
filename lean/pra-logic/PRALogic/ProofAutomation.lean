import PRALogic.Hilbert
import PRALogic.Completeness
import PRALogic.Protocol

/-!
# Scoped object-PRA proof recipes

A recipe computes a finite ordered list of actual object sequents and
assembles a derivation using the original calculus, once those obligations
are proved. The proof field is not a raw proof-data codec.
-/
set_option autoImplicit false

namespace Aperture.PRA.Object.Automation
open Bridge

structure Goal where
  context : List Fm
  target : Fm

def Goal.proved (A : Theory) (g : Goal) : Prop :=
  Derives A g.context g.target

inductive Solved (A : Theory) : List Goal → Prop where
  | nil : Solved A []
  | cons {g : Goal} {gs : List Goal} : g.proved A → Solved A gs → Solved A (g::gs)

theorem Solved.get {A : Theory} {gs : List Goal} (s : Solved A gs)
    (g : Goal) (h : g ∈ gs) : g.proved A := by
  induction s with
  | nil => contradiction
  | cons d _ ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact d
    · exact ih h

structure Recipe (g : Goal) where
  obligations : List Goal
  assemble : ∀ A : Theory, (∀ o ∈ obligations, o.proved A) → g.proved A

namespace Recipe
variable {g h k : Goal}

theorem finish (r : Recipe g) {A : Theory} (s : Solved A r.obligations) :
    g.proved A :=
  r.assemble A s.get

/-- The goal is the only unsolved obligation. -/
def hole (g : Goal) : Recipe g :=
  ⟨[g],fun _ p => p g (by simp)⟩

/-- Transform the result through an actual derivation constructor or
previously proved admissible rule; no new assumptions. -/
def map (r : Recipe g) (f : ∀ A, g.proved A → h.proved A) : Recipe h :=
  ⟨r.obligations,fun A p => f A (r.assemble A p)⟩

/-- Compose two high-level subrecipes. The residual goals are the
concatenation of their actual sequent lists. -/
def combine (l : Recipe g) (r : Recipe h)
    (f : ∀ A, g.proved A → h.proved A → k.proved A) : Recipe k :=
  ⟨l.obligations ++ r.obligations,fun A p =>
    f A (l.assemble A fun o z => p o (List.mem_append.mpr (.inl z)))
      (r.assemble A fun o z => p o (List.mem_append.mpr (.inr z)))⟩

def assumption (Γ : List Fm) (p : Fm) (mem : p ∈ Γ) :
    Recipe ⟨Γ,p⟩ :=
  ⟨[],fun _ _ => Derives.hyp mem⟩

def reflexivity (Γ : List Fm) (t : Tm) :
    Recipe ⟨Γ,.eq t t⟩ :=
  ⟨[],fun _ _ => Derives.refl t⟩

def introWith {Γ : List Fm} {p q : Fm}
    (body : Recipe ⟨p::Γ,q⟩) : Recipe ⟨Γ,.imp p q⟩ :=
  body.map (fun _ d => Derives.impI d)

def implication (Γ : List Fm) (p q : Fm) :
    Recipe ⟨Γ,.imp p q⟩ :=
  introWith (hole ⟨p::Γ,q⟩)

def andWith {Γ : List Fm} {p q : Fm}
    (l : Recipe ⟨Γ,p⟩) (r : Recipe ⟨Γ,q⟩) :
    Recipe ⟨Γ,p.conj q⟩ :=
  l.combine r (fun A h k => (hilbert A Γ).and_intro h k)

def conjunction (Γ : List Fm) (p q : Fm) :
    Recipe ⟨Γ,p.conj q⟩ :=
  andWith (hole ⟨Γ,p⟩) (hole ⟨Γ,q⟩)

def transWith {Γ : List Fm} {t u v : Tm}
    (l : Recipe ⟨Γ,.eq t u⟩) (r : Recipe ⟨Γ,.eq u v⟩) :
    Recipe ⟨Γ,.eq t v⟩ :=
  l.combine r (fun _ h k => Derives.trans h k)

def equalityChain (Γ : List Fm) (t u v : Tm) :
    Recipe ⟨Γ,.eq t v⟩ :=
  transWith (hole ⟨Γ,.eq t u⟩) (hole ⟨Γ,.eq u v⟩)

/-- Exactly one equality obligation per argument of the actual PR symbol. -/
def congruence (Γ : List Fm) {n : Nat} (f : PR n)
    (v w : Fin n → Tm) :
    Recipe ⟨Γ,.eq (.op f v) (.op f w)⟩ where
  obligations := List.ofFn (fun i : Fin n => ⟨Γ,.eq (v i) (w i)⟩)
  assemble _ p := Derives.cong f (fun i =>
    p ⟨Γ,.eq (v i) (w i)⟩ (List.mem_ofFn.mpr ⟨i,rfl⟩))

/-- Real primitive-recursion equations; no residual theorem is required. -/
def recZero (Γ : List Fm) {n : Nat} (b : PR n) (r : PR (n+2)) (v : Fin n → Tm) :
    Recipe ⟨Γ,.eq (.op (.recN b r) (push .zero v)) (.op b v)⟩ :=
  ⟨[],fun _ _ => Derives.recZ b r v⟩

def recSucc (Γ : List Fm) {n : Nat} (b : PR n) (r : PR (n+2)) (t : Tm)
    (v : Fin n → Tm) :
    Recipe ⟨Γ,.eq (.op (.recN b r) (push t.succ v))
      (.op r (push (.op (.recN b r) (push t v)) (push t v)))⟩ :=
  ⟨[],fun _ _ => Derives.recS b r t v⟩

/-- Automatically choose the exact fresh variable required by the
historical induction rule. The caller does not supply a freshness proof. -/
def fresh (Γ : List Fm) (p : Fm) := cut Γ p

def inductionWith (Γ : List Fm) (p : Fm) (t : Tm)
    (base : Recipe ⟨Γ,p.plug .zero⟩)
    (step : Recipe ⟨p.plug (.var (fresh Γ p))::Γ,
      p.plug (.succ (.var (fresh Γ p)))⟩) :
    Recipe ⟨Γ,p.plug t⟩ :=
  base.combine step (fun _ b s => Derives.induction p t (fresh Γ p) (Nat.le_refl _) b s)

/-- Both base and step sequents are computed from the matrix and argument. -/
def induction (Γ : List Fm) (p : Fm) (t : Tm) :
    Recipe ⟨Γ,p.plug t⟩ :=
  inductionWith Γ p t (hole ⟨Γ,p.plug .zero⟩)
    (hole ⟨p.plug (.var (fresh Γ p))::Γ,p.plug (.succ (.var (fresh Γ p)))⟩)

end Recipe

/-- The exact free-variable object formula of Protocol.checked.
Object variable 0 is the input and variable 1 is the stage. The
matrix's variable 0 is the induction variable and variable 1 is the
input parameter before plugging. -/
def protocolInput (p : Protocol) : Fm :=
  .eq (.one p.check (.var 0)) (.succ .zero)

def protocolMatrix (p : Protocol) : Fm :=
  .eq (.three p.valid (.var 0) (.var 1) (.two p.cert (.var 0) (.var 1))) (.succ .zero)

def protocolClaim (p : Protocol) : Fm :=
  .imp (protocolInput p) ((protocolMatrix p).plug (.var 1))

/-- A protocol determines its object formula, the authenticated-input
context, the induction matrix and both local proof obligations. -/
def protocolRecipe (p : Protocol) : Recipe ⟨[],protocolClaim p⟩ :=
  Recipe.introWith (Recipe.induction [protocolInput p] (protocolMatrix p) (.var 1))

theorem protocolGoals (p : Protocol) :
    (protocolRecipe p).obligations =
      [ ⟨[protocolInput p],(protocolMatrix p).plug .zero⟩,
        ⟨(protocolMatrix p).plug (.var (Recipe.fresh [protocolInput p] (protocolMatrix p))) ::
            [protocolInput p],
          (protocolMatrix p).plug
            (.succ (.var (Recipe.fresh [protocolInput p] (protocolMatrix p))))⟩ ] := rfl

/-- Expose the computed residual obligations; apply only real constructors
of Solved. No proposition over the intended Nat model enters this tactic. -/
macro "pra_recipe " r:term : tactic =>
  `(tactic| (refine (Recipe.finish $r) ?_; repeat' first
    | apply Solved.cons | exact Solved.nil))

/-- Normalize the explicit object valuation bridge, using checked equations. -/
macro "pra_read" : tactic =>
  `(tactic| simp only [Fm.holdsConj,Fm.holdsDisj,Fm.holdsNeg,Fm.holds,
    Tm.valOne,Tm.valTwo,Tm.valThree,Tm.valSucc,Tm.valZero,Tm.val])

/-- Open an arbitrary-model semantic residual through the actual
free-variable PRA completeness theorem. This is not a proof-data printer.
The marked model, theory validity, valuation and contextual hypotheses
remain available to the caller. -/
macro "pra_model " m:ident s:ident v:ident c:ident : tactic =>
  `(tactic| (apply complete; intro $m _ _ $s $v $c))

end Aperture.PRA.Object.Automation

