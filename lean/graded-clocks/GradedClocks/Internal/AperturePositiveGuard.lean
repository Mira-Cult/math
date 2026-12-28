import GradedClocks.Internal.AperturePositiveRec
import GradedClocks.Internal.ApertureWitnessFactor

/-! Convert negative proofs whose continuations expect the actual
represented relation to the equation-based correction protocol.
A promised double-negated equation is not inspected as a Boolean:
the positive program runs inside its continuation. -/
namespace Aperture.Bridge.Positive
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N Slots NatFlow Values)
open Counter (Comp Arr)
open Syntax (Proper)
variable {n m : Nat} {g : Stream} {R : PRel} {ρ : Pure.Oracle.Env}

open Counter (Guard FalseAt Protect Negative Correct)
variable (p : PR 2) (g : Stream)

abbrev RelT := ty (Formula.formula p)
abbrev GuardT := fn N (jt (RelT p))
abbrev PreT := fn (GuardT p) N

def valuation (i : Nat) := Formula.push (g (i+1)) (Formula.push (g i) fun _ => 0)
def At (i : Nat) : PRel :=
  sem g (Counter.R p g) (valuation g i) (fun _ _ _ => False) (Formula.formula p)
def Offers := All g (fun i => J g (Counter.R p g) (At p g i))

structure GraphNegative where
  term : E
  typed : Check [Counter.Op] term (PreT p)
  sound : ∀ g, Comp g (Arr g (Offers p g) (Counter.R p g)) (.run term initial)

-- d, e, k i, h, i, k, u, oracle. The incoming d certifies the true equation.
def present : E := .bind (.succ 4)
  (.bind (.call 8 5) (.bind (.call 9 1)
    (.bind ((compile p).term Fin.val) (.call 7 0))))
def onEdge : E := .bind (.lam (present p)) (.call 1 0)
def handler : E := .bind (.call 2 1) (.bind (.lam (onEdge p)) (.call 1 0))
def lift (u : E) : E := .bind u
  (.lam (.bind (.lam (.lam (handler p))) (.call 2 0)))

abbrev Locals := [fn (RelT p) N,N,Guard,PreT p,Counter.Op]
abbrev InEdge := Counter.J :: fn Counter.Bad N :: Locals p

def presentTyped : Check (N::InEdge p) (present p) N := by
  apply Check.bind (Check.succ (i := 4) rfl)
  apply Check.bind (a := N) (Check.call (a := N) rfl rfl)
  apply Check.bind (a := N) (Check.call (a := N) rfl rfl)
  let Γ := N::N::N::N::InEdge p
  have h : NatFlow Γ (n := 2) Fin.val := by
    intro i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  have term : Check Γ ((compile p).term Fin.val) (RelT p) := by
    unfold RelT Formula.formula
    rw [matchesTy]
    exact (compile p).checked _ _ h
  exact .bind term (.call (a := RelT p) rfl rfl)

def onEdgeTyped : Check (InEdge p) (onEdge p) N :=
  .bind (a := Counter.Op) (.lam (presentTyped p)) (.call (a := Counter.Op) rfl rfl)

def handlerTyped : Check (Locals p) (handler p) N :=
  .bind (a := fn Counter.Bad N) (.call (a := N) rfl rfl)
    (.bind (a := Counter.Bad) (.lam (onEdgeTyped p)) (.call (a := Counter.Bad) rfl rfl))

def liftTyped {u} (hu : Check [Counter.Op] u (PreT p)) : Check [Counter.Op] (lift p u) Counter.Pre :=
  .bind hu (.lam (.bind (a := GuardT p) (.lam (.lam (handlerTyped p)))
    (.call (a := GuardT p) rfl rfl)))

def locals (h : Data) (i : Nat) (k u : Data) :=
  extend h (extend (.num i) (extend k (extend u initial)))

theorem presentSound (i : Nat) (h k u a t d : Data)
    (hh : Arr g (At p g i) (Counter.R p g) h)
    (e : test p (g (i+1)) (g i) = 1) :
    Comp g (Counter.R p g) (.run (present p)
      (extend d (extend t (extend a (locals h i k u))))) := by
  let ρ := extend d (extend t (extend a (locals h i k u)))
  let σ := extend (.num (g (i+1))) (extend (.num (g i)) (extend (.num (i+1)) ρ))
  have hv : Values σ Fin.val (cons (g (i+1)) (cons (g i) Fin.elim0)) := by
    intro j
    exact Fin.cases rfl (fun l => Fin.cases rfl (fun r => Fin.elim0 r) l) j
  obtain ⟨w,hw,ok⟩ := edge (g := g) (R := Counter.R p g)
    p (valuation g i) (fun _ _ _ => False) Fin.val hv e
  obtain ⟨y,hy,good⟩ := hh _ ok
  exact ⟨y,.bind (.succ (n := i) rfl)
    (.bind (.call (.read (i := i))) (.bind (.call (.read (i := i+1)))
      (.bind hw (.call hy)))),good⟩

theorem onEdgeSound (i : Nat) (h k u a : Data)
    (hh : Arr g (At p g i) (Counter.R p g) h) :
    FalseAt p g i (.clos (onEdge p) (extend a (locals h i k u))) := by
  intro t ht
  obtain ⟨y,hy,ok⟩ := ht (.clos (present p) (extend t (extend a (locals h i k u))))
    (fun d hd => by
      obtain ⟨x,hx,good⟩ := presentSound p g i h k u a t d hh hd.2
      exact ⟨x,.beta hx,good⟩)
  exact ⟨y,.beta (.bind .lam (.call hy)),ok⟩

theorem offers (u k : Data) (hk : Protect p g k) :
    Offers p g (.clos (.lam (handler p)) (extend k (extend u initial))) := by
  intro i
  refine ⟨_,.beta .lam,?_⟩
  intro h hh
  obtain ⟨a,ha,acc⟩ := hk i
  obtain ⟨y,hy,ok⟩ := acc _ (onEdgeSound p g i h k u a hh)
  exact ⟨y,.beta (.bind (.call ha) (.bind .lam (.call hy))),ok⟩

def convert (c : GraphNegative p) : Negative p where
  term := lift p c.term
  typed := liftTyped p c.typed
  sound g := by
    obtain ⟨u,hu,ok⟩ := c.sound g
    refine ⟨_,.bind hu .lam,?_⟩
    intro k hk
    obtain ⟨y,hy,good⟩ := ok _ (offers p g u k hk)
    exact ⟨y,.beta (.bind .lam (.call hy)),good⟩

theorem correct (c : GraphNegative p) :
    Correct p (Counter.discharge p (convert p c)) :=
  fun g => Counter.adequate p g (convert p c)

abbrev Front := (i : Input Formula.formula) → GraphNegative i.code

def stages (back : Backend) (front : Front) : Stages Formula.formula :=
  Counter.assemble back (fun i => convert i.code (front i))

theorem liftNodes (u : E) :
    Arith.nodes (lift p u) = Arith.nodes u + Arith.nodes ((compile p).term Fin.val) + 22 := by
  simp only [lift,handler,onEdge,present,Arith.nodes]
  omega

theorem dischargeNodes (c : GraphNegative p) :
    Arith.nodes (Counter.discharge p (convert p c)).term =
      Arith.nodes c.term + Arith.nodes ((compile p).term Fin.val) + 2*Arith.budget p + 109 := by
  change Arith.nodes (Counter.answer p (lift p c.term)) = _
  rw [Counter.answerNodes,liftNodes]
  omega

end Aperture.Bridge.Positive
