import OrdinalAnalysisAdaptersGroundReaderFunctional436.SigmaForms
/-! Finite bounded-search realization of the concrete Δ₁ comprehension
formulas. The bound is an explicit argument; these lemmas do not extract
a bound from arbitrary classical derivations. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace Ground.RelativeFrontend
open Aperture.Bridge Aperture.Batch
open Ground.Small Ground.Small.Op
open L2Logic.L2

def candidate (b : Block) : RTerm :=
  app₂ b (left (.proj 0)) (right (.proj 0))

theorem candidateExact (b : Block) (f : Oracle) (w e : Nat) :
    val (candidate b) f (encode w e)=run b f w e := by
  unfold candidate val
  rw [evApp₂,evLeft,evRight]
  change run b f (decode (encode w e)).1 (decode (encode w e)).2=_
  rw [decoded]

/-- Finite iterator testing that every candidate below the given bound
fails. Its arity is exactly (bound, packed assignment). -/
def noWitness (b : Block) : Block :=
  allCount (negCode (candidate b))

theorem noWitnessExact (b : Block) (f : Oracle) (N e : Nat) :
    run (noWitness b) f N e=0 ↔ ∀ w<N,¬Sat b f w e := by
  rw [noWitness,allCountExact]
  simp only [negCodeExact,candidateExact,Sat]

def decision (b : Block) : Block := pick (noWitness b) one .zero

theorem decisionExact (b : Block) (f : Oracle) (N e : Nat) :
    run (decision b) f N e=0 ↔ ∃ w<N,Sat b f w e := by
  unfold decision run
  rw [evPick]
  change (if run (noWitness b) f N e=0 then 1 else 0)=0 ↔ _
  by_cases h : run (noWitness b) f N e=0
  · simp only [h,ite_true]
    change (1:Nat)=0 ↔ _
    simp only [Nat.one_ne_zero,false_iff,not_exists,not_and]
    exact (noWitnessExact b f N e).mp h
  · simp only [h,ite_false]
    simp only [true_iff]
    apply Classical.byContradiction
    intro n
    exact h ((noWitnessExact b f N e).mpr (by
      intro w hw hs; exact n ⟨w,hw,hs⟩))

/-- If the Σ₁ predicate and Π₁ predicate agree at the assignment,
one finite positive or negative receipt suffices. The correct decision
is stable under every larger bound. -/
theorem deltaStable (Γ : List Nat) (d : L2Logic.RCA0.DeltaData)
    (b c : Block) (hb : sigmaCode Γ d.p=some b)
    (hc : piCounter Γ d.q=some c) (f : Oracle) (e : Nat)
    (agree : d.p.holds (packedEnv Γ e) (oracleSets f) ↔
      d.q.holds (packedEnv Γ e) (oracleSets f)) :
    ∃ N, ∀ M≥N,
      (run (decision b) f M e=0 ↔ d.p.holds (packedEnv Γ e) (oracleSets f)) ∧
      (run (decision c) f M e=0 ↔ ¬d.p.holds (packedEnv Γ e) (oracleSets f)) := by
  by_cases h : d.p.holds (packedEnv Γ e) (oracleSets f)
  · obtain ⟨w,hw⟩ := (sigmaCodeSound Γ d.p b hb f e).mpr h
    refine ⟨w+1,fun M hM=>⟨?_,?_⟩⟩
    · rw [decisionExact]
      exact ⟨fun _=>h,fun _=>⟨w,by omega,hw⟩⟩
    · rw [decisionExact]
      exact ⟨fun ⟨v,_,hv⟩=>fun a=>(piCounterSound Γ d.q c hc f e).mp ⟨v,hv⟩ (agree.mp a),
        fun bad=>False.elim (bad h)⟩
  · have nq : ¬d.q.holds (packedEnv Γ e) (oracleSets f) := fun hq=>h (agree.mpr hq)
    obtain ⟨w,hw⟩ := (piCounterSound Γ d.q c hc f e).mpr nq
    refine ⟨w+1,fun M hM=>⟨?_,?_⟩⟩
    · rw [decisionExact]
      exact ⟨fun ⟨v,_,hv⟩=>(sigmaCodeSound Γ d.p b hb f e).mp ⟨v,hv⟩,
        fun np=>False.elim (h np)⟩
    · rw [decisionExact]
      exact ⟨fun _=>h,fun _=>⟨w,by omega,hw⟩⟩

/-- One cutoff works simultaneously on every specified finite roster of
packed assignments. This is a finite approximation lemma, not a uniform
infinite comprehension operator. -/
theorem deltaFinite (Γ : List Nat) (d : L2Logic.RCA0.DeltaData)
    (b c : Block) (hb : sigmaCode Γ d.p=some b)
    (hc : piCounter Γ d.q=some c) (f : Oracle) (es : List Nat)
    (agree : ∀ e∈es,d.p.holds (packedEnv Γ e) (oracleSets f) ↔
      d.q.holds (packedEnv Γ e) (oracleSets f)) :
    ∃ N, ∀ M≥N, ∀ e∈es,
      (run (decision b) f M e=0 ↔ d.p.holds (packedEnv Γ e) (oracleSets f)) ∧
      (run (decision c) f M e=0 ↔ ¬d.p.holds (packedEnv Γ e) (oracleSets f)) := by
  induction es with
  | nil=>exact ⟨0,by simp⟩
  | cons e es ih=>
    obtain ⟨a,ha⟩:=deltaStable Γ d b c hb hc f e (agree e (by simp))
    obtain ⟨n,hn⟩:=ih (fun x hx=>agree x (by simp [hx]))
    refine ⟨max a n,fun M hM x hx=>?_⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ha M (by omega)
    · exact hn M (by omega) x hx

#print axioms decisionExact
#print axioms deltaStable
#print axioms deltaFinite
end Ground.RelativeFrontend
