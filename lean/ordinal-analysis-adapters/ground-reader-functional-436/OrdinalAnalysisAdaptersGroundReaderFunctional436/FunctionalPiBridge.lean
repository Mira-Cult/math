import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaSource
/-! Dual numeric presentation of a universal arithmetic formula.
The canonical witness supplies its bounded matrix witness at every
tuple. From a failed canonical trial extract a numeric refutation;
a valid refutation can challenge any functional witness. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2

structure PiBridge (Γ : List Ty) (p : Form) where
  test : Term Γ FTy
  canonical : Pack Γ (shape p).witness
  extract : Term Γ (arrows (shape p).counter .nat)
  refute : Pack Γ ((shape p).counter.map (arrows (.nat::(shape p).witness)))

def PiBridge.answer {Γ p} (d : PiBridge Γ p) (f : Nat→Nat) (ρ : DEnv Γ)
    (c : Values (shape p).counter) : Nat :=
  Values.callOne (shape p).counter (d.extract.den f ρ) c

def PiBridge.counter {Γ p} (d : PiBridge Γ p) (f : Nat→Nat) (ρ : DEnv Γ)
    (n : Nat) (w : Values (shape p).witness) : Values (shape p).counter :=
  Values.call (.nat::(shape p).witness) (shape p).counter (d.refute.den f ρ) (.cons n w)

structure PiBridge.Valid {Γ p} (d : PiBridge Γ p) (e : Env Γ) : Prop where
  truthExact : ∀ f ρ, (∃ n,d.test.den f ρ n=0)↔¬truth (e.den f ρ) p
  extractCorrect : ∀ f ρ c, ¬holds (e.den f ρ) p (d.canonical.den f ρ) c→
    d.test.den f ρ (d.answer f ρ c)=0
  refuteCorrect : ∀ f ρ n w,d.test.den f ρ n=0→
    ¬holds (e.den f ρ) p w (d.counter f ρ n w)

def PiBridge.rename {Γ Δ p} (d : PiBridge Γ p) (r : Ren Γ Δ) : PiBridge Δ p :=
  ⟨d.test.rename r,d.canonical.rename r,d.extract.rename r,d.refute.rename r⟩
def PiBridge.subst {Γ Δ p} (d : PiBridge Γ p) (s : Sub Γ Δ) : PiBridge Δ p :=
  ⟨d.test.subst s,d.canonical.subst s,d.extract.subst s,d.refute.subst s⟩

theorem PiBridge.rename_exact {Γ Δ p} (d : PiBridge Γ p) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) :
    ((d.rename r).test.den f δ=d.test.den f ρ) ∧
    ((d.rename r).canonical.den f δ=d.canonical.den f ρ) ∧
    ((d.rename r).extract.den f δ=d.extract.den f ρ) ∧
    ((d.rename r).refute.den f δ=d.refute.den f ρ) :=
  ⟨Term.rename_den _ _ _ _ _ h,Pack.rename_den _ _ _ _ _ h,
    Term.rename_den _ _ _ _ _ h,Pack.rename_den _ _ _ _ _ h⟩

theorem PiBridge.subst_exact {Γ Δ p} (d : PiBridge Γ p) (s : Sub Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A),(s i).den f δ=ρ i) :
    ((d.subst s).test.den f δ=d.test.den f ρ) ∧
    ((d.subst s).canonical.den f δ=d.canonical.den f ρ) ∧
    ((d.subst s).extract.den f δ=d.extract.den f ρ) ∧
    ((d.subst s).refute.den f δ=d.refute.den f ρ) :=
  ⟨Term.subst_den _ _ _ _ _ h,Pack.subst_den _ _ _ _ _ h,
    Term.subst_den _ _ _ _ _ h,Pack.subst_den _ _ _ _ _ h⟩

def PiBridge.ofDecision {Γ p} (d : Decision Γ p) : PiBridge Γ p :=
  let W:=.nat::(shape p).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  ⟨.lam ((unary negTest d.test).rename (fun {_} i=>.there i)),d.witness,
    Term.abstract (shape p).counter Γ .zero,
    Pack.abstract W Γ (Pack.call (shape p).witness (shape p).counter (d.reject.rename r)
      (tailPack (Pack.args W Γ)))⟩

theorem PiBridge.ofDecision_test {Γ p} (d : Decision Γ p) (f : Nat→Nat) (ρ : DEnv Γ) (n : Nat) :
    (PiBridge.ofDecision d).test.den f ρ n=0 ↔ d.test.den f ρ≠0 := by
  change ((unary negTest d.test).rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _))).den f (extendD ρ n)=0↔_
  rw [Term.rename_den (fun {_} i=>(Var.there i : Var (.nat::Γ) _)) (unary negTest d.test) f ρ (extendD (A:=.nat) ρ n) (fun {_} _=>rfl),unary_den,negTestExact]

theorem PiBridge.ofDecision_counter {Γ p} (d : Decision Γ p) (f : Nat→Nat) (ρ : DEnv Γ)
    (n : Nat) (w : Values (shape p).witness) :
    (PiBridge.ofDecision d).counter f ρ n w=d.refute w f ρ := by
  let W:=.nat::(shape p).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ (.cons n w)
  unfold PiBridge.counter PiBridge.ofDecision Decision.refute
  rw [Pack.abstract_den,Pack.den_call]
  have h:=tailPackExact (Pack.args W Γ) f δ
  rw [Pack.args_den] at h
  change (tailPack (Pack.args W Γ)).den f δ=w at h
  rw [Pack.rename_den r d.reject f ρ δ (fun {_} i=>liftRen_den W Γ ρ (.cons n w) i),h]

theorem PiBridge.ofDecision_valid {Γ p} (d : Decision Γ p) (e : Env Γ) (h : d.Valid e) :
    (PiBridge.ofDecision d).Valid e := by
  constructor
  · intro f ρ
    constructor
    · rintro ⟨n,hn⟩ hp
      exact (PiBridge.ofDecision_test d f ρ n).mp hn ((h.exact f ρ).mpr hp)
    · intro hn
      exact ⟨0,(PiBridge.ofDecision_test d f ρ 0).mpr (fun t=>hn ((h.exact f ρ).mp t))⟩
  · intro f ρ c hc
    apply (PiBridge.ofDecision_test d f ρ _).mpr
    exact fun t=>hc (h.good f ρ c t)
  · intro f ρ n w ht
    rw [PiBridge.ofDecision_counter]
    exact h.bad f ρ w ((PiBridge.ofDecision_test d f ρ n).mp ht)

#print axioms PiBridge.ofDecision_valid
end Ground.Elementary.Functional
