import OrdinalAnalysisAdaptersGroundReaderFunctional436.BoundedForms
/-! Exact prenex Σ₁ source formula front end to the actual witness-block
calculus of relative primitive-recursive tests. Existential witnesses
are packed in the original Cantor-pair order. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace Ground.RelativeFrontend
open Aperture.Bridge Aperture.Batch
open Ground.Small Ground.Small.Op
open L2Logic.L2

def sigmaCode (Γ : List Nat) : SForm→Option Block
  | .neg (.all0 x (.neg p)) => (sigmaCode (x::Γ) p).map ex
  | p => (boundedCode Γ p).map atom

theorem sigmaCodeExact (Γ : List Nat) (p : SForm) :
    (sigmaCode Γ p).isSome=true ↔ L2Logic.RCA0.SigmaOne p := by
  fun_induction sigmaCode Γ p <;>
    simp_all [L2Logic.RCA0.SigmaOne,L2Logic.RCA0.Bounded,boundedCodeExact,Option.isSome_map]

theorem sigmaCodeSound (Γ : List Nat) (p : SForm) (b : Block)
    (h : sigmaCode Γ p=some b) (f : Oracle) (e : Nat) :
    (∃ w,Sat b f w e) ↔ p.holds (packedEnv Γ e) (oracleSets f) := by
  fun_induction sigmaCode Γ p generalizing b e
  case case1 =>
    rename_i Γ x p ih
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a,ha,rfl⟩:=h
    simp only [Form.holds,Classical.not_forall_not]
    change (∃ w,Sat (ex a) f w e) ↔ ∃ v,p.holds ((packedEnv Γ e).update x v) (oracleSets f)
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨(decode w).1,?_⟩
      rw [←packedExtend]
      exact (ih a ha _).mp ⟨(decode w).2,(satEx a f w e).mp hw⟩
    · rintro ⟨v,hv⟩
      rw [←packedExtend] at hv
      obtain ⟨w,hw⟩:=(ih a ha _).mpr hv
      refine ⟨encode v w,?_⟩
      rw [satEx,decoded]
      exact hw
  all_goals simp only [Option.map_eq_some_iff] at h
  all_goals obtain ⟨a,ha,rfl⟩:=h
  all_goals rw [←boundedCodeSound _ _ _ ha f e]
  all_goals simp [satAtom]

/-- Counterexample blocks for the dual Π₁ source syntax. A bounded
formula is tested by the negation of its compiled zero-test; an
unbounded universal exposes a witness of failure. -/
def piCounter (Γ : List Nat) : SForm→Option Block
  | p@(.all0 x q) =>
    match boundedCode Γ p with
    | some a=>some (atom (negCode a))
    | none=>(piCounter (x::Γ) q).map ex
  | p=>(boundedCode Γ p).map (fun a=>atom (negCode a))

theorem piCounterExact (Γ : List Nat) (p : SForm) :
    (piCounter Γ p).isSome=true ↔ L2Logic.RCA0.PiOne p := by
  fun_induction piCounter Γ p <;>
    simp_all [L2Logic.RCA0.PiOne,L2Logic.RCA0.Bounded,boundedCodeExact,Option.isSome_map]
  case case1 =>
    rename_i Γ x q a h
    exact Or.inl ((boundedCodeExact Γ (.all0 x q)).mp (by rw [h]; rfl))
  case case2 =>
    rename_i Γ x q h ih
    intro b
    have c := (boundedCodeExact Γ (.all0 x q)).mpr b
    rw [h] at c
    contradiction

theorem piCounterSound (Γ : List Nat) (p : SForm) (b : Block)
    (h : piCounter Γ p=some b) (f : Oracle) (e : Nat) :
    (∃ w,Sat b f w e) ↔ ¬p.holds (packedEnv Γ e) (oracleSets f) := by
  fun_induction piCounter Γ p generalizing b e <;>
    simp_all [Form.holds,Option.map_eq_some_iff,satAtom,negCodeExact,boundedCodeSound]
  case case1 =>
    rename_i Γ x q a eq
    subst b
    simp [satAtom,negCodeExact,boundedCodeSound Γ (.all0 x q) a eq,Form.holds]
  case case2 =>
    rename_i Γ x q eq ih
    obtain ⟨a,ha,rfl⟩:=h
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨(decode w).1,?_⟩
      rw [←packedExtend]
      exact (ih a ha _).mp ⟨(decode w).2,(satEx a f w e).mp hw⟩
    · rintro ⟨v,hv⟩
      rw [←packedExtend] at hv
      obtain ⟨w,hw⟩:=(ih a ha _).mpr hv
      refine ⟨encode v w,?_⟩
      rw [satEx,decoded]
      exact hw
  case case3 =>
    rename_i Γ p hx
    obtain ⟨a,ha,rfl⟩:=h
    simp [satAtom,negCodeExact,boundedCodeSound Γ p a ha]

#print axioms sigmaCodeExact
#print axioms sigmaCodeSound
#print axioms piCounterExact
#print axioms piCounterSound
end Ground.RelativeFrontend
