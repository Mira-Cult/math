import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalGraphReceipt
/-! Ordinary constant conjunction witnesses and their two exact
opponent-selected component challenges, for arbitrary formulas. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2

def conjWitness {Γ p q} (a : Pack Γ (shape p).witness) (b : Pack Γ (shape q).witness) :
    Pack Γ (shape (Form.and p q)).witness :=
  Pack.abstract (andArg p q) Γ ((a.append b).rename (liftRen (andArg p q) Γ))

def conjLeftRequest {Γ p q} (a : Pack Γ (shape p).witness) (b : Pack Γ (shape q).witness)
    (c : Pack Γ (shape (Form.and p q)).counter) : Pack Γ (shape p).counter :=
  impChallenge (p:=p) (q:=.neg q) c a b

def conjRightRequest {Γ p q} (a : Pack Γ (shape p).witness) (b : Pack Γ (shape q).witness)
    (c : Pack Γ (shape (Form.and p q)).counter) : Pack Γ (shape q).counter :=
  Pack.call (shape q).witness (shape q).counter (impOut (p:=p) (q:=.neg q) c a) b

theorem conjWitnessExact {Γ p q} (a : Pack Γ (shape p).witness) (b : Pack Γ (shape q).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (c : Values (shape (Form.and p q)).counter) :
    Values.call (andArg p q) (andResp p q) ((conjWitness a b).den f ρ) c=(a.den f ρ).append (b.den f ρ) := by
  unfold conjWitness
  erw [Pack.abstract_den,Pack.rename_den _ _ f ρ (bindEnv (andArg p q) ρ c)
    (fun {_} i=>liftRen_den (andArg p q) Γ ρ c i),Pack.den_append]

theorem conjWitness_valid {Γ p q} (a : Pack Γ (shape p).witness) (b : Pack Γ (shape q).witness)
    (c : Values (shape (Form.and p q)).counter) (e : DEnvS) (f : Nat→Nat) (ρ : DEnv Γ)
    (hp : holds e p (a.den f ρ) (impChallengeV (p:=p) (q:=.neg q) c (a.den f ρ) (b.den f ρ)))
    (hq : holds e q (b.den f ρ) (Values.call (shape q).witness (shape q).counter
      (impOutV (p:=p) (q:=.neg q) c (a.den f ρ)) (b.den f ρ))) :
    holds e (Form.and p q) ((conjWitness a b).den f ρ) c := by
  change ¬holds e (andNeg p q) c (Values.call (andArg p q) (andResp p q) ((conjWitness a b).den f ρ) c)
  erw [conjWitnessExact]
  intro h
  exact ((holdsImp e c (a.den f ρ) (b.den f ρ)).mp h hp) hq

theorem conjLeftRequestExact {Γ p q} (a : Pack Γ (shape p).witness) (b : Pack Γ (shape q).witness)
    (c : Pack Γ (shape (Form.and p q)).counter) (f : Nat→Nat) (ρ : DEnv Γ) :
    (conjLeftRequest a b c).den f ρ=impChallengeV (p:=p) (q:=.neg q) (c.den f ρ) (a.den f ρ) (b.den f ρ) :=
  impChallengeExact c a b f ρ

theorem conjRightRequestExact {Γ p q} (a : Pack Γ (shape p).witness) (b : Pack Γ (shape q).witness)
    (c : Pack Γ (shape (Form.and p q)).counter) (f : Nat→Nat) (ρ : DEnv Γ) :
    (conjRightRequest a b c).den f ρ=Values.call (shape q).witness (shape q).counter
      (impOutV (p:=p) (q:=.neg q) (c.den f ρ) (a.den f ρ)) (b.den f ρ) := by
  unfold conjRightRequest
  erw [Pack.den_call,impOutExact]

#print axioms conjWitness_valid
end Ground.Elementary.Functional
