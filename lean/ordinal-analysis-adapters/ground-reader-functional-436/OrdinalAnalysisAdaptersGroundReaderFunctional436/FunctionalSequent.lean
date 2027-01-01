import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalContexts
/-! A sequent witness is a tuple of elementary functions from premise
witnesses, and a separate tuple of counterexample functions from those
witnesses and the conclusion's challenge. Correctness is independent
of which finite-type function values can be named syntactically. -/
set_option autoImplicit false
namespace Ground.Elementary.Functional
open L2Logic.L2

structure SequentCode (Γ : List Ty) (ps : List Form) (p : Form) where
  out : Pack Γ ((shape p).witness.map (arrows (contextWitness ps)))
  request : Pack Γ ((contextCounter ps).map (arrows (contextWitness ps++(shape p).counter)))

def SequentCode.outAt {Γ ps p} (d : SequentCode Γ ps p) (x : Pack Γ (contextWitness ps)) :
    Pack Γ (shape p).witness :=
  Pack.call (contextWitness ps) (shape p).witness d.out x
def SequentCode.requestAt {Γ ps p} (d : SequentCode Γ ps p) (x : Pack Γ (contextWitness ps))
    (y : Pack Γ (shape p).counter) : Pack Γ (contextCounter ps) :=
  Pack.call (contextWitness ps++(shape p).counter) (contextCounter ps) d.request (x.append y)

def SequentCode.rename {Γ Δ ps p} (d : SequentCode Γ ps p) (r : Ren Γ Δ) : SequentCode Δ ps p :=
  ⟨d.out.rename r,d.request.rename r⟩

def SequentCode.outValue {Γ ps p} (d : SequentCode Γ ps p) (f : Nat→Nat) (ρ : DEnv Γ)
    (x : Values (contextWitness ps)) : Values (shape p).witness :=
  Values.call (contextWitness ps) (shape p).witness (d.out.den f ρ) x
def SequentCode.requestValue {Γ ps p} (d : SequentCode Γ ps p) (f : Nat→Nat) (ρ : DEnv Γ)
    (x : Values (contextWitness ps)) (y : Values (shape p).counter) : Values (contextCounter ps) :=
  Values.call (contextWitness ps++(shape p).counter) (contextCounter ps) (d.request.den f ρ) (x.append y)

def SequentCode.Valid {Γ ps p} (d : SequentCode Γ ps p) (e : Env Γ) : Prop :=
  ∀ f (ρ : DEnv Γ) x y,
    contextHolds (e.den f ρ) ps x (d.requestValue f ρ x y) →
      holds (e.den f ρ) p (d.outValue f ρ x) y

theorem SequentCode.outAtExact {Γ ps p} (d : SequentCode Γ ps p)
    (x : Pack Γ (contextWitness ps)) (f : Nat→Nat) (ρ : DEnv Γ) :
    (d.outAt x).den f ρ=d.outValue f ρ (x.den f ρ) :=
  Pack.den_call _ _ _ _ _ _

theorem SequentCode.requestAtExact {Γ ps p} (d : SequentCode Γ ps p)
    (x : Pack Γ (contextWitness ps)) (y : Pack Γ (shape p).counter) (f : Nat→Nat) (ρ : DEnv Γ) :
    (d.requestAt x y).den f ρ=d.requestValue f ρ (x.den f ρ) (y.den f ρ) := by
  unfold requestAt requestValue
  rw [Pack.den_call,Pack.den_append]

theorem SequentCode.outRename {Γ Δ ps p} (d : SequentCode Γ ps p) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A), δ (r i)=ρ i) (x : Values (contextWitness ps)) :
    (d.rename r).outValue f δ x=d.outValue f ρ x := by
  unfold outValue rename
  rw [Pack.rename_den r d.out f ρ δ h]
theorem SequentCode.requestRename {Γ Δ ps p} (d : SequentCode Γ ps p) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A), δ (r i)=ρ i) (x : Values (contextWitness ps))
    (y : Values (shape p).counter) :
    (d.rename r).requestValue f δ x y=d.requestValue f ρ x y := by
  unfold requestValue rename
  rw [Pack.rename_den r d.request f ρ δ h]

theorem SequentCode.validRename {Γ Δ ps p} (d : SequentCode Γ ps p) (e : Env Γ)
    (valid : d.Valid e) (r : Ren Γ Δ) : (d.rename r).Valid (e.rename r) := by
  intro f δ x y h
  let ρ : DEnv Γ := fun {_} i=>δ (r i)
  have q : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun _=>rfl
  rw [Env.rename_den e r f ρ δ q,d.requestRename r f ρ δ q] at h
  rw [Env.rename_den e r f ρ δ q,d.outRename r f ρ δ q]
  exact valid f ρ x y h

def SequentCode.closed {Γ p} (w : Pack Γ (shape p).witness) : SequentCode Γ [] p :=
  ⟨Pack.abstract [] Γ w,.nil⟩

theorem SequentCode.closedValid {Γ p} (w : Pack Γ (shape p).witness) (e : Env Γ)
    (h : ∀ f ρ y, holds (e.den f ρ) p (w.den f ρ) y) : (closed (p:=p) w).Valid e := by
  intro f ρ x y _
  cases x
  change holds (e.den f ρ) p (Values.call [] (shape p).witness ((Pack.abstract [] Γ w).den f ρ) .nil) y
  have eq:=Pack.abstract_den [] Γ w f ρ .nil
  rw [eq]
  exact h f ρ y

#print axioms SequentCode.validRename
#print axioms SequentCode.closedValid
end Ground.Elementary.Functional
