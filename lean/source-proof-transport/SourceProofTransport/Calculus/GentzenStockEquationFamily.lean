import SourceProofTransport.Calculus.GentzenStockTransformedEquation

namespace Aperture.Tier.GentzenTypedECompositional.StockHanded
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)
open Native.Ask (Check)

theorem transforms_profile {R : Candidate} {ρ : Env} {old : Data} {p : Nat → Nat}
    (prior : Profile p (eqAnswer 0 0) R old) :
    Profile (fun m => p m+22) (eqAnswer 0 0) R (transformed old ρ) := by
  intro m k hk
  have quote := latent_from_actual_compiled (material:=p)
    (compiled_body_produce (ρ:=ρ) prior)
  have e := quote m k hk
  have arith : (p m+2)+15+5 = p m+22 := by omega
  change Budget (.invoke (transformed old ρ) k) (p m+22) R
  exact arith ▸ e

def transformTyped : Check 0 [P,Oracle] realizedStockTransform P :=
  (Source.realizeTyped (Source.stable Source.numeric c A (by decide +kernel))
    actualCompiler originalFrame (.add 0 rfl .nil) .nil).typing

def family : Nat → E
  | 0 => Source.yes
  | n+1 => .bind (family n) realizedStockTransform

def familyTyped : (n : Nat) → Check 0 [Oracle] (family n) P
  | 0 => (Source.yesTyped _).typing
  | n+1 => .bind (familyTyped n) transformTyped

def formed : Nat → Env → Data
  | 0,ρ => .clos eqCode ρ
  | n+1,ρ => transformed (formed n ρ) ρ

private theorem billBindLeaf {ρ : Env} {f b : E} {v out : Data} {n q : Nat}
    (e : Bill (.run f ρ) (.leaf v) n)
    (k : Bill (.run b (extend v ρ)) (.leaf out) q) :
    Bill (.run (.bind f b) ρ) (.leaf out) (n+q+1) := by
  refine Bill.bind (k:=fun _ => .leaf out) e ?_
  intro y h
  cases h
  exact k

theorem actual_formation (n : Nat) (ρ : Env) :
    Bill (.run (family n) ρ) (.leaf (formed n ρ)) (1+8*n) := by
  induction n with
  | zero =>
    change Bill (.run Source.yes ρ) (.leaf (.clos eqCode ρ)) (1+8*0)
    simpa using (show Bill (.run Source.yes ρ) (.leaf (.clos eqCode ρ)) 1 from .lam)
  | succ n ih =>
    have out := billBindLeaf ih (actual_transformed_formation (formed n ρ) ρ)
    have fee : (1+8*n)+7+1 = 1+8*(n+1) := by omega
    exact fee ▸ out

theorem actual_hereditary_quote (n : Nat) (ρ : Env) (R : Candidate) :
    Profile (fun m => m+4+22*n) (eqAnswer 0 0) R (formed n ρ) := by
  induction n with
  | zero =>
    intro m
    simpa [formed] using (canonical_quoting_eq (ρ:=ρ) (R:=R) (m:=m) (a:=0))
  | succ n rules =>
    intro m k hk
    have h := transforms_profile (ρ:=ρ) rules m k hk
    have fee : m+4+22*n+22 = m+4+22*(n+1) := by omega
    change Budget (.invoke (transformed (formed n ρ) ρ) k) (m+4+22*(n+1)) R
    exact fee ▸ h

theorem not_literal_any_positive (n : Nat) (ρ cap : Env) :
    formed (n+1) ρ ≠ .clos eqCode cap := no_reflexive_replacement _ _ _

/-- Two independent uses of the same immutable source-generated proof
must pay their own caller-sensitive bills. This does not duplicate a
booking or infer that there is only one actual demand. -/
theorem arbitrary_two_actual_handlers (n : Nat) (ρ : Env) {k1 k2 : Data}
    {R : Candidate} {m1 m2 : Nat}
    (first : BFn m1 (eqAnswer 0 0) R k1) (second : BFn m2 (eqAnswer 0 0) R k2) :
    Budget (.invoke (formed n ρ) k1) (m1+4+22*n) R ∧
    Budget (.invoke (formed n ρ) k2) (m2+4+22*n) R :=
  ⟨actual_hereditary_quote n ρ R _ _ first,actual_hereditary_quote n ρ R _ _ second⟩

#print axioms familyTyped
#print axioms actual_formation
#print axioms actual_hereditary_quote
#print axioms arbitrary_two_actual_handlers

end Aperture.Tier.GentzenTypedECompositional.StockHanded
