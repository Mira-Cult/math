import OrdinalAnalysisAdaptersBuchholzPi11436.NamedProof
import ParameterFreeReadersCoding.SourceProofTrace

/-! Retain and transport the actual finite proof trace, rather than
infer source derivability from a typed reader's standard-model
realizability. Each explicit arithmetic/row leaf must be separately
discharged by a literal object proof. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.ACA0.Context

variable {A : AtomFamily} {m : Nat} {T : F→Prop} {e : E} {Δ : List F}

def LeafProofs (A : AtomFamily) (m : Nat) (T : F→Prop) (e : E) (Δ : List F) : Prop :=
  ∀ p (_a : TraceAxiom m p) (P : F), Tr A e p P → D T Δ P

theorem traceDerives {p : Formula} (d : ProofTrace m p) {P : F}
    (ge : good e) (leaf : LeafProofs A m T e Δ) (hP : Tr A e p P) :
    D T Δ P := by
  refine @ProofTrace.rec m
    (fun p _=>∀ P,Tr A e p P→D T Δ P)
    (fun Γ _=>∀ Δ0,TrCtx A e Γ Δ0→∀ P∈Δ0,D T Δ P)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ p d P hP
  · intro p a P hP
    exact leaf _ a _ hP
  · intro Γ p d roster ih P hP
    obtain ⟨Δ0,hΓ⟩:=existsCtx A e Γ
    have a := translate d.proof ge hΓ hP T
    exact LogicCommon.Hilbert.Context.applyClose (L2Logic.ACA0.Context.hilbert T)
      (lift a) (ih Δ0 hΓ)
  · intro p d _ P hP
    exact lift (translate d ge .nil hP T)
  · intro p q f a ih jh Q hQ
    obtain ⟨P0,hP0⟩:=existsTr A e p
    exact mp (ih _ (.imp hP0 hQ)) (jh _ hP0)
  · intro p q he d ih P hP
    subst q
    exact ih _ hP
  · intro Δ0 h
    cases h
    simp
  · intro p Γ d ds ih jh Δ0 hΓ P hP
    cases hΓ with
    | cons hp hΓ =>
      rcases List.mem_cons.mp hP with rfl|hP
      · exact ih _ hp
      · exact jh _ hΓ _ hP

#print axioms traceDerives
end ParameterFreeReaders.ObjectID.Named
