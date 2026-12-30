import SourceProofTransport.Calculus.GentzenOrdinalBurstSource

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote.StableBurst
open Z3Source
open Aperture.Pure.Oracle (E Data Run initial)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)
open Aperture.Tier.Native.Ask (Check)

local notation "ℕₜ" => Ty.ground
abbrev O := Ty.arr ℕₜ ℕₜ
abbrev Witness := Burst.Same (.num 0)
abbrev EqValue (R : Data → Type) (v : Data) := Invω (fun x => Invω Witness R x) R v

def canonicalOffer (ρ : Env) (R : Data → Type) : EqValue R (.clos StockHanded.eqCode ρ) := by
  intro k returns
  let σ := extend k ρ
  have witness : Online (.run .zero σ) Witness := Online.value ⟨rfl⟩ (fun _ => .zero)
  exact (witness.bindE (fun x hx => (returns x hx).parent
    (Actual.call (ρ:=extend x σ) (i:=1) (j:=0)))).parent (Actual.beta (b:=StockHanded.eqCode))

def c : Ctx := .empty 2
def goal : Fm := .eqN .zero .zero
def src := Source.equalN c .zero
def generated := E.bind Source.yes (.call 1 0)

theorem exactAuthored (γ : Source.Frame c) :
    src.term (γ.push (Source.dual goal)) .nil (.add 0 rfl .nil) = generated := rfl

def realProducer (ρ : Env) (R : Data → Type) :
    Invω (fun k => Invω (EqValue R) R k) R (.clos generated ρ) := by
  intro native supply
  let σ := extend native ρ
  have proofValue : Online (.run Source.yes σ) (EqValue R) :=
    Online.value (canonicalOffer σ R) (fun _ => .lam)
  exact (proofValue.bindE (fun x hx => (supply x hx).parent
    (Actual.call (ρ:=extend x σ) (i:=1) (j:=0)))).parent (Actual.beta (b:=generated))

/-- This is the actual closure returned by the generated stock Eq
stabilizer, not the literal EqRefl offer with its producer discarded. -/
def stableValue (ρ : Env) (R : Data → Type) : EqValue R (StockHanded.realizedEq generated ρ) := by
  intro k returns
  let d := StockHanded.retainedProducer generated ρ
  let σ := extend k (extend d (extend d ρ))
  have callback : Invω (EqValue R) R (.clos (.call 0 1) σ) := by
    intro x hx
    exact ((hx k returns).parent (Actual.call (ρ:=extend x σ) (i:=0) (j:=1))).parent
      (Actual.beta (b:=.call 0 1) (x:=x))
  have offerBack := Online.value callback (fun g => show Actual g
    (.run (.lam (.call 0 1)) σ) (.clos (.call 0 1) σ) [.tick] from .lam)
  have exactCollect := offerBack.bindE (fun f hf =>
    ((realProducer ρ R) f hf).parent (Actual.call (ρ:=extend f σ) (i:=2) (j:=0)))
  exact exactCollect.parent (Actual.beta (b:=StockHanded.collectBody)
    (ρ:=extend d (extend d ρ)) (x:=k))

def ticks {α : Type} : Nat → Plan α → Plan α
  | 0,p => p
  | n+1,p => .tick (ticks n p)

theorem ticks_value {α : Type} (n : Nat) (x : α) (g : Stream) :
    (ticks n (.done x)).result g = x := by
  induction n <;> simp_all [ticks, Plan.result]

theorem ticks_only {α : Type} (n : Nat) (x : α) (g : Stream) :
    (ticks n (.done x)).trace g = List.replicate n .tick := by
  induction n <;> simp_all [ticks, Plan.trace,List.replicate_succ]

def realizeE (Δ : Source.Frame c) :=
  Source.realize (Source.stable Source.numeric c goal (by decide +kernel)) src Δ .nil .nil

def actualStable (Δ : Source.Frame c) (ρ : Env) (R : Data → Type) :
    Online (.run (realizeE Δ) ρ) (EqValue R) where
  plan := ticks 7 (.done ⟨StockHanded.realizedEq generated ρ,stableValue ρ R⟩)
  sound g := by
    rw [ticks_only,ticks_value]
    change Actual g
      (.run (.bind (.lam generated) (.bind Source.Stabilize.join (.call 0 1))) ρ)
      (StockHanded.realizedEq generated ρ) [.tick,.tick,.tick,.tick,.tick,.tick,.tick]
    exact .bind .lam (.bind .lam (.call (.beta .lam)))

def frame : Source.Frame c := ((Source.Frame.start 2).push O).push O
def program : E := .bind (.lam Burst.body) (.bind (realizeE frame) (.call 0 1))

def programTyped : Check 0 [O] program ℕₜ :=
  .bind (.lam Burst.bodyTyped) (.bind
    (Source.realizeTyped (Source.stable Source.numeric c goal (by decide +kernel)) src frame .nil .nil).typing
    (.call (a:=O) rfl rfl))

def sentCallback : Invω Witness Witness (.clos Burst.body initial) := by
  intro x hx
  have e := hx.down
  exact (Burst.actualBody (ρ:=extend x initial) e rfl).parent
    (Actual.beta (b:=Burst.body) (ρ:=initial) (x:=x))

def actualProgram : Online (.run program initial) Witness := by
  let cb := Online.value sentCallback (fun _ => show Actual _ (.run (.lam Burst.body) initial)
    (.clos Burst.body initial) [.tick] from .lam)
  exact cb.bindE (fun y hy =>
    (actualStable frame (extend y initial) Witness).bindE (fun proof live =>
      (live y hy).parent (Actual.call (ρ:=extend proof (extend y initial)) (i:=0) (j:=1))))

theorem preserves_actual_source_eq (g : Stream) : Run g (.run program initial) (.num 0) := by
  have h := (actualProgram.sound g).erases
  rw [(actualProgram.plan.result g).2.down] at h
  exact h

#print axioms programTyped
#print axioms actualStable
#print axioms actualProgram
#print axioms preserves_actual_source_eq
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote.StableBurst
