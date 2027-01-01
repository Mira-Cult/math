import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyPackedWitness
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
variable {B : Bank}
theorem packedNormalizedEquivReady (history : PR 2) (p : PR 3) (A : NamedTy) (W : WitnessData) :
    Nonempty {d : WitnessEquiv B (runtimeTruth history p)
      (unpackWitness A (packWitness (normalizeWitness A W))) (normalizeWitness A W) // d.ready history p} := by
  induction A generalizing W with
  | nat | var | named=>exact ⟨⟨.dummy,True.intro⟩⟩
  | arr A C _ ih=>
    cases h:localBool (.arr A C) with
    | true=>
      have h₁ : normalizeWitness (.arr A C) W=.dummy := by simp [normalizeWitness,h]
      have h₂ : unpackWitness (.arr A C) (packWitness .dummy)=.dummy := by simp [unpackWitness,h]
      rw [h₁,h₂]
      exact ⟨⟨.dummy,True.intro⟩⟩
    | false=>
      have build (Arg K : Formula) (V : WitnessData)
          (hn : normalizeWitness (.arr A C) W=.arr Arg K (normalizeWitness C V)) :
          Nonempty {d : WitnessEquiv B (runtimeTruth history p)
            (unpackWitness (.arr A C) (packWitness (normalizeWitness (.arr A C) W))) (normalizeWitness (.arr A C) W) // d.ready history p} := by
        rw [hn]
        have hu : unpackWitness (.arr A C) (packWitness (.arr Arg K (normalizeWitness C V)))=
            .arr (slice (packColumns Arg K (packFamily (packWitness (normalizeWitness C V)))) (.num 0))
              (slice (packColumns Arg K (packFamily (packWitness (normalizeWitness C V)))) (.num 1))
              (unpackWitness C (slice (shiftPred (slice (packColumns Arg K (packFamily (packWitness (normalizeWitness C V)))) (.num 2))) (.var 0))) := by simp [unpackWitness,h,packWitness]
        rw [hu]
        obtain ⟨⟨d,hd⟩⟩ := packedNextEquivReady (B:=B) history p Arg K (normalizeWitness C V)
        obtain ⟨⟨e,he⟩⟩ := unpackWitnessEquivReady C d history p hd
        obtain ⟨⟨f,hf⟩⟩ := ih V
        let a:=columnEquiv (B:=B) history p Arg K (packFamily (packWitness (normalizeWitness C V))) 0 (by decide)
        let k:=columnEquiv (B:=B) history p Arg K (packFamily (packWitness (normalizeWitness C V))) 1 (by decide)
        exact ⟨⟨.arr a k (e.trans f),columnEquiv_ready _ _ _ _ _ _ _,columnEquiv_ready _ _ _ _ _ _ _,WitnessEquiv.trans_ready _ _ _ _ he hf⟩⟩
      cases W with
      | dummy=>apply build truePred truePred .dummy; simp [normalizeWitness,h]
      | arr Arg K W=>apply build Arg K W; simp [normalizeWitness,h]
      | poly a k w=>apply build truePred truePred .dummy; simp [normalizeWitness,h]
  | all C ih=>
    have build (Arg K : Formula) (V : WitnessData)
        (hn : normalizeWitness (.all C) W=.poly Arg K (normalizeWitness C V)) :
        Nonempty {d : WitnessEquiv B (runtimeTruth history p)
          (unpackWitness (.all C) (packWitness (normalizeWitness (.all C) W))) (normalizeWitness (.all C) W) // d.ready history p} := by
      rw [hn]
      obtain ⟨⟨d,hd⟩⟩ := packedNextEquivReady (B:=B) history p Arg K (normalizeWitness C V)
      obtain ⟨⟨e,he⟩⟩ := unpackWitnessEquivReady C d history p hd
      obtain ⟨⟨f,hf⟩⟩ := ih V
      let a:=columnEquiv (B:=B) history p Arg K (packFamily (packWitness (normalizeWitness C V))) 0 (by decide)
      let k:=columnEquiv (B:=B) history p Arg K (packFamily (packWitness (normalizeWitness C V))) 1 (by decide)
      exact ⟨⟨.poly a k (e.trans f),columnEquiv_ready _ _ _ _ _ _ _,columnEquiv_ready _ _ _ _ _ _ _,WitnessEquiv.trans_ready _ _ _ _ he hf⟩⟩
    cases W with
    | dummy=>apply build truePred truePred .dummy; rfl
    | arr a k w=>apply build truePred truePred .dummy; rfl
    | poly u k w=>apply build u k w; rfl
#print axioms packedNormalizedEquivReady
end ParameterFreeReaders.Buchholz.ID.Candidates
