import GradedClocks.Internal.AperturePositiveGuard
import GradedClocks.Internal.ApertureReflectRec

/-! Lift equation-negative terms to represented-graph negative terms.
The two program interfaces entail each other, not equality of traces.
The proof-to-program transformation itself is not supplied. -/
namespace Aperture.Bridge.Reflect
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N Slots)
open Counter (Comp Arr)
open Syntax (Proper)
open Positive (fn jt exT andT bundleT packedT imageTy baseT stepT stT gdT PRel Real
  Atom J Both Ex Bundle Packed St Gd image)
variable {n m : Nat} {g : Stream} {R P Q : PRel} {ρ : Pure.Oracle.Env}
  {u v : E} {Γ : List Proper} {a b : Proper} {i : Nat} {p q r : Prop}

open Positive (GraphNegative GuardT PreT RelT valuation At Offers Front)
open Counter (Guard Protect Negative TrueAt FalseAt)

variable (p : PR 2) (g : Stream)

def relation : Typed (compile p).term (RelT p) := by
  unfold RelT Formula.formula
  rw [Positive.matchesTy]
  exact (compile p).typed

def relay : E := .bind (compile p).term (.bind (.call 0 1) (.call 4 0))
def handler : E := .bind (.call 2 1) (.bind (.lam (relay p)) (.call 1 0))
def lift (u : E) : E := .bind u
  (.lam (.bind (.lam (.lam (handler p))) (.call 2 0)))

abbrev Locals := [Counter.Bad,N,GuardT p,Counter.Pre,Counter.Op]
abbrev InRelay := RelT p :: fn (fn (RelT p) N) N :: Locals p
def relayTyped : Check (InRelay p) (relay p) N :=
  .bind (relation p _) (.bind (a := jt N) (.call (a := RelT p) rfl rfl)
    (.call (a := jt N) rfl rfl))

def handlerTyped : Check (Locals p) (handler p) N :=
  .bind (a := fn (fn (RelT p) N) N) (.call (a := N) rfl rfl)
    (.bind (a := fn (RelT p) N) (.lam (relayTyped p)) (.call (a := fn (RelT p) N) rfl rfl))

def liftTyped {u} (d : Check [Counter.Op] u Counter.Pre) :
    Check [Counter.Op] (lift p u) (PreT p) :=
  .bind d (.lam (.bind (a := Guard) (.lam (.lam (handlerTyped p)))
    (.call (a := Guard) rfl rfl)))

def locals (h : Data) (i : Nat) (k u : Data) :=
  extend h (extend (.num i) (extend k (extend u initial)))

theorem relaySound (i : Nat) (h k u a : Data)
    (hh : FalseAt p g i h) :
    Arr g (At p g i) (Counter.R p g) (.clos (relay p) (extend a (locals h i k u))) := by
  intro t ht
  obtain ⟨f,hf,good⟩ := edge (g := g) (R := Counter.R p g) p (valuation g i)
    (fun _ _ _ => False) (extend t (extend a (locals h i k u)))
  obtain ⟨e,he,eq⟩ := good _ ht
  obtain ⟨z,hz,ok⟩ := hh _ eq
  exact ⟨z,.beta (.bind hf (.bind (.call he) (.call hz))),ok⟩

theorem protects (u k : Data) (hk : Offers p g k) :
    Protect p g (.clos (.lam (handler p)) (extend k (extend u initial))) := by
  intro i
  refine ⟨_,.beta .lam,?_⟩
  intro h hh
  obtain ⟨a,ha,arr⟩ := hk i
  obtain ⟨z,hz,ok⟩ := arr _ (relaySound p g i h k u a hh)
  exact ⟨z,.beta (.bind (.call ha) (.bind .lam (.call hz))),ok⟩

def convert (c : Negative p) : GraphNegative p where
  term := lift p c.term
  typed := liftTyped p c.typed
  sound g := by
    obtain ⟨u,hu,ok⟩ := c.sound g
    refine ⟨_,.bind hu .lam,?_⟩
    intro k hk
    obtain ⟨z,hz,good⟩ := ok _ (protects p g u k hk)
    exact ⟨z,.beta (.bind .lam (.call hz)),good⟩

theorem convertible : Nonempty (GraphNegative p) ↔ Nonempty (Negative p) :=
  ⟨fun h => h.elim fun c => ⟨Positive.convert p c⟩,fun h => h.elim fun c => ⟨convert p c⟩⟩

def recover (s : Stages Formula.formula) : Front :=
  fun i => convert i.code (Counter.recover s i)

theorem precise :
    Nonempty (Stages Formula.formula) ↔ Backend ∧ Nonempty Front := by
  constructor
  · rintro ⟨s⟩; exact ⟨s.toBackend,⟨recover s⟩⟩
  · rintro ⟨b,⟨f⟩⟩; exact ⟨Positive.stages b f⟩

end Aperture.Bridge.Reflect
