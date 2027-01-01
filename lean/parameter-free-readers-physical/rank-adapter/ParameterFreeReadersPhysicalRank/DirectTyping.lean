import ParameterFreeReadersPhysicalRank.DirectIR
import GradedClocks.ClosedOpening.PhysicalAdequacy
import GradedClocks.ClosedOpening.FastCheck

namespace ParameterFreeReaders.VeblenWitness.DirectIR
open ParameterFreeReaders.PhysicalPlacement
open Aperture.Tier Aperture.Graded.Port Aperture.Graded.ParametricRealize
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

/-- Exact semantic term of the ordinary typing checker; types are
erased but every lambda, application and fork is retained. -/
theorem inferredPure (t : IR) (names : List Nat) (Γ : List Aperture.Tier.Ty)
    (w : Inferred Γ) (h : inferFast names Γ t=some w) :
    pureErase names t=some w.2.1 := by
  induction t generalizing names Γ w with
  | var i a=>
    simp only [inferFast,pureErase] at h ⊢
    cases e : findName i names with
    | none=>simp [e] at h
    | some k=>
      simp only [e,Option.bind,bind] at h
      split at h
      · cases h; rfl
      · contradiction
  | lam i a t ih=>
    simp only [inferFast,pureErase] at h ⊢
    cases e : inferFast (i::names) (a.view::Γ) t with
    | none=>simp [e] at h
    | some x=>
      obtain ⟨b,m,p⟩:=x
      simp only [e,Option.bind,bind,Option.some.injEq] at h
      cases h
      rw [ih (i::names) (a.view::Γ) _ e]
      rfl
  | app f x ih ik=>
    simp only [inferFast,pureErase] at h ⊢
    cases ef : inferFast names Γ f with
    | none=>simp [ef] at h
    | some vf=>
      obtain ⟨a,m,p⟩:=vf
      cases a <;> simp [ef] at h
      rename_i u b
      cases ex : inferFast names Γ x with
      | none=>simp [ex] at h
      | some vx=>
        obtain ⟨c,v,e⟩:=vx
        simp only [ex,Option.bind,bind] at h
        split at h
        · cases h
          rw [ih _ _ _ ef,ik _ _ _ ex]
          rfl
        · contradiction
  | gen s t ih=>
    simp only [inferFast,pureErase] at h ⊢
    cases e : inferFast names (Γ.map (rename (bump 0))) t with
    | none=>simp [e] at h
    | some x=>
      obtain ⟨b,m,p⟩:=x
      simp only [e,Option.bind,bind,Option.some.injEq] at h
      have he := ih names (Γ.map (rename (bump 0))) _ e
      cases h
      exact he
  | spec t a ih=>
    simp only [inferFast,pureErase] at h ⊢
    cases e : inferFast names Γ t with
    | none=>simp [e] at h
    | some x=>
      obtain ⟨b,m,p⟩:=x
      have he := ih names Γ _ e
      cases b <;> simp [e] at h
      cases h
      exact he
  | port t ih=>
    simp only [inferFast,pureErase] at h ⊢
    cases e : inferFast names Γ t with
    | none=>simp [e] at h
    | some x=>
      obtain ⟨b,m,p⟩:=x
      simp only [e,Option.bind,bind] at h
      split at h
      · cases h
        rw [ih _ _ _ e]
        rfl
      · contradiction
  | endMark=>cases h; rfl
  | _=>contradiction

def typedIR (t : IR) : Option (Sigma fun m : Aperture.Pure.T=>Deriv [] m .ground) := do
  let ⟨a,m,h⟩ ← inferFast [] [] t
  if e : a=.ground then some ⟨m,e ▸ h⟩ else none

def factorIR (t : IR) : Option Aperture.Tier.Factor.P := do
  let (a,p) ← inferFactor [] [] t
  if a=.ground then some p else none

theorem typedIRFactor (t : IR) :
    (typedIR t).map (fun w=>Aperture.Tier.Factor.factor w.2)=factorIR t := by
  unfold typedIR factorIR
  rw [←inferFactorExact]
  cases e : inferFast [] [] t with
  | none=>rfl
  | some w=>
    obtain ⟨a,m,h⟩:=w
    by_cases eq : a=.ground
    · subst a; rfl
    · simp [forgetDeriv,eq]

theorem typedIRPure {t : IR} {w : Sigma fun m : Aperture.Pure.T=>Deriv [] m .ground}
    (h : typedIR t=some w) : pureErase [] t=some w.1 := by
  unfold typedIR at h
  cases e : inferFast [] [] t with
  | none=>simp [e] at h
  | some x=>
    obtain ⟨a,m,p⟩:=x
    simp only [e,Option.bind,bind] at h
    split at h
    · cases h
      exact inferredPure _ _ _ _ e
    · contradiction

def modeIR (t : IR) : Option (ModeProg 0) := do
  let p ← factorIR t
  if h : p.color≤0 then some (modeErase id 0 p h) else none

theorem modeIRWitness {t : IR} {u : ModeProg 0} (h : modeIR t=some u) :
    ∃ w : Sigma fun m : Aperture.Pure.T=>Deriv [] m .ground,
      ∃ hc : (Aperture.Tier.Factor.factor w.2).color≤0,
      typedIR t=some w ∧ modeErase id 0 (Aperture.Tier.Factor.factor w.2) hc=u := by
  unfold modeIR at h
  rw [←typedIRFactor] at h
  cases e : typedIR t with
  | none=>simp [e] at h
  | some w=>
    rw [e] at h
    simp only [Option.map_some,Option.bind,bind] at h
    split at h
    · rename_i hc
      exact ⟨w,hc,rfl,Option.some.inj h⟩
    · contradiction

def physicalIR (t : IR) := ParameterFreeReaders.PhysicalPlacement.factor [.port] t

def gammaPlan := physicalIR gammaIR
def gammaSuccPlan := physicalIR gammaSuccIR

def gammaTyped : Option (Sigma fun t : FactorPlan=>TypedFactor 1 (Plan.initial t.height) t) := do
  let t ← gammaPlan
  let h ← t.checkRootFast 1
  some ⟨t,h⟩
def gammaSuccTyped : Option (Sigma fun t : FactorPlan=>TypedFactor 1 (Plan.initial t.height) t) := do
  let t ← gammaSuccPlan
  let h ← t.checkRootFast 1
  some ⟨t,h⟩

#print axioms inferredPure
#print axioms typedIRFactor
#print axioms modeIRWitness
end ParameterFreeReaders.VeblenWitness.DirectIR
