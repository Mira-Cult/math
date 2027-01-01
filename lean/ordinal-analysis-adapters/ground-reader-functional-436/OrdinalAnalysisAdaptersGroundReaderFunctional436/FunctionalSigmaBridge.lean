import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalBounded
/-! Numeric witness representation of a raw functional matrix.
The extraction program receives the raw witness, installs an explicit
counterfunctional, and reads a single Cantor-coded numeric witness.
The reverse direction turns a valid numeric witness into an elementary
raw witness that survives every counterexample. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

structure SigmaBridge (Γ : List Ty) (p : Form) where
  test : Term Γ FTy
  extract : Term Γ (arrows (shape p).witness .nat)
  challenge : Pack Γ ((shape p).counter.map (arrows (shape p).witness))
  synth : Pack Γ ((shape p).witness.map (arrows [.nat]))

def SigmaBridge.answer {Γ p} (d : SigmaBridge Γ p) (f : Nat→Nat) (ρ : DEnv Γ)
    (w : Values (shape p).witness) : Nat :=
  Values.callOne (shape p).witness (d.extract.den f ρ) w
def SigmaBridge.counter {Γ p} (d : SigmaBridge Γ p) (f : Nat→Nat) (ρ : DEnv Γ)
    (w : Values (shape p).witness) : Values (shape p).counter :=
  Values.call (shape p).witness (shape p).counter (d.challenge.den f ρ) w
def SigmaBridge.synthValue {Γ p} (d : SigmaBridge Γ p) (f : Nat→Nat) (ρ : DEnv Γ) (n : Nat) :
    Values (shape p).witness :=
  Values.call [.nat] (shape p).witness (d.synth.den f ρ) (.cons n .nil)

structure SigmaBridge.Valid {Γ p} (d : SigmaBridge Γ p) (e : Env Γ) : Prop where
  truthExact : ∀ f ρ, (∃ n,d.test.den f ρ n=0)↔truth (e.den f ρ) p
  extractCorrect : ∀ f ρ w,holds (e.den f ρ) p w (d.counter f ρ w)→d.test.den f ρ (d.answer f ρ w)=0
  synthCorrect : ∀ f ρ n c,d.test.den f ρ n=0→holds (e.den f ρ) p (d.synthValue f ρ n) c

def SigmaBridge.rename {Γ Δ p} (d : SigmaBridge Γ p) (r : Ren Γ Δ) : SigmaBridge Δ p :=
  ⟨d.test.rename r,d.extract.rename r,d.challenge.rename r,d.synth.rename r⟩
def SigmaBridge.subst {Γ Δ p} (d : SigmaBridge Γ p) (s : Sub Γ Δ) : SigmaBridge Δ p :=
  ⟨d.test.subst s,d.extract.subst s,d.challenge.subst s,d.synth.subst s⟩

theorem SigmaBridge.rename_exact {Γ Δ p} (d : SigmaBridge Γ p) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) :
    ((d.rename r).test.den f δ=d.test.den f ρ) ∧
    ((d.rename r).extract.den f δ=d.extract.den f ρ) ∧
    ((d.rename r).challenge.den f δ=d.challenge.den f ρ) ∧
    ((d.rename r).synth.den f δ=d.synth.den f ρ) :=
  ⟨Term.rename_den _ _ _ _ _ h,Term.rename_den _ _ _ _ _ h,
    Pack.rename_den _ _ _ _ _ h,Pack.rename_den _ _ _ _ _ h⟩

theorem SigmaBridge.subst_exact {Γ Δ p} (d : SigmaBridge Γ p) (s : Sub Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A),(s i).den f δ=ρ i) :
    ((d.subst s).test.den f δ=d.test.den f ρ) ∧
    ((d.subst s).extract.den f δ=d.extract.den f ρ) ∧
    ((d.subst s).challenge.den f δ=d.challenge.den f ρ) ∧
    ((d.subst s).synth.den f δ=d.synth.den f ρ) :=
  ⟨Term.subst_den _ _ _ _ _ h,Term.subst_den _ _ _ _ _ h,
    Pack.subst_den _ _ _ _ _ h,Pack.subst_den _ _ _ _ _ h⟩

def SigmaBridge.ofDecision {Γ p} (d : Decision Γ p) : SigmaBridge Γ p :=
  ⟨.lam (d.test.rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _))),
    Term.abstract (shape p).witness Γ .zero,
    d.reject,Pack.abstract [.nat] Γ (d.witness.rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _)))⟩

theorem SigmaBridge.ofDecision_valid {Γ p} (d : Decision Γ p) (e : Env Γ) (h : d.Valid e) :
    (SigmaBridge.ofDecision d).Valid e := by
  constructor
  · intro f ρ
    have H : ∀ n : Nat,((SigmaBridge.ofDecision d).test.den f ρ n)=d.test.den f ρ := by
      intro n
      change (d.test.rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _))).den f (extendD (A:=.nat) ρ n)=_
      exact Term.rename_den _ _ _ _ _ (fun {_} _=>rfl)
    constructor
    · rintro ⟨n,hn⟩
      exact (h.exact f ρ).mp (H n ▸ hn)
    · intro q
      exact ⟨0,(H 0).symm ▸ (h.exact f ρ).mpr q⟩
  · intro f ρ w hw
    change (d.test.rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _))).den f (extendD (A:=.nat) ρ ((SigmaBridge.ofDecision d).answer f ρ w))=0
    rw [Term.rename_den (fun {_} i=>(Var.there i : Var (.nat::Γ) _)) d.test f ρ _ (fun {_} _=>rfl)]
    apply Classical.byContradiction
    intro ht
    exact h.bad f ρ w ht hw
  · intro f ρ n c ht
    change (d.test.rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _))).den f (extendD (A:=.nat) ρ n)=0 at ht
    rw [Term.rename_den (fun {_} i=>(Var.there i : Var (.nat::Γ) _)) d.test f ρ _ (fun {_} _=>rfl)] at ht
    have v:=h.good f ρ c ht
    change holds (e.den f ρ) p (Values.call [.nat] (shape p).witness
      ((Pack.abstract [.nat] Γ (d.witness.rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _)))).den f ρ) (.cons n .nil)) c
    have eq:=Pack.abstract_den [.nat] Γ (d.witness.rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _))) f ρ (.cons n .nil)
    rw [eq]
    change holds (e.den f ρ) p ((d.witness.rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _))).den f (extendD (A:=.nat) ρ n)) c
    rw [Pack.rename_den (fun {_} i=>(Var.there i : Var (.nat::Γ) _)) d.witness f ρ _ (fun {_} _=>rfl)]
    exact v

#print axioms SigmaBridge.rename_exact
#print axioms SigmaBridge.subst_exact
#print axioms SigmaBridge.ofDecision_valid
end Ground.Elementary.Functional
