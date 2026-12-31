import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.OmegaOrbitSeed
import OrdinalAnalysisAdaptersBuchholzMathlib436.OmegaSpecialization
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Ordinal ClassicalBuchholz Generalized
open scoped InitialSeg Ordinal
noncomputable section

def omegaEncodeTag (a : TagCarrier omegaIndex) : WithTop Nat :=
  if a.val=0 then ⊤ else (omegaRank a.val : WithTop Nat)

theorem omegaTag_before (a b : TagCarrier omegaIndex) :
    tagLT a b ↔ omegaEncodeTag a<omegaEncodeTag b := by
  rcases omega_validCases a.val a.property with ha|⟨n,ha⟩
  · rw [show omegaEncodeTag a=⊤ by simp [omegaEncodeTag,ha]]
    simp [tagLT,ha,omega_top_false]
  · rcases omega_validCases b.val b.property with hb|⟨m,hb⟩
    · rw [show omegaEncodeTag a=(n : WithTop Nat) by simp [omegaEncodeTag,ha,omegaPos_ne,omegaRank_pos],
        show omegaEncodeTag b=⊤ by simp [omegaEncodeTag,hb]]
      simp [tagLT,ha,hb,omega_pos_top]
    · rw [show omegaEncodeTag a=(n : WithTop Nat) by simp [omegaEncodeTag,ha,omegaPos_ne,omegaRank_pos],
        show omegaEncodeTag b=(m : WithTop Nat) by simp [omegaEncodeTag,hb,omegaPos_ne,omegaRank_pos]]
      have e : (↑n : WithTop Nat)<↑m ↔ n<m := WithTop.coe_lt_coe
      rw [e]
      simpa [tagLT,ha,hb] using omega_before_pos n m

theorem omegaWO : IsWellOrder (TagCarrier omegaIndex) tagLT :=
  tagOrder (orbitEncoding (fun _=>oneEncoding))
    (Subrelation.wf (fun h=>(omegaTag_before _ _).mp h)
      (InvImage.wf omegaEncodeTag wellFounded_lt))

def omegaOrdinalSeed : CoherentOrdinalIndex := ⟨omegaCoherent,omegaWO⟩

theorem omegaSeedHeight : omegaOrdinalSeed.height=ω := by
  let : IsWellOrder (TagCarrier omegaIndex) tagLT := omegaWO
  let f : ((·<·) : Nat→Nat→Prop) ≺i (@tagLT omegaIndex) := {
    toFun := fun n=>⟨omegaPos n,omegaPos_valid n⟩
    inj' := by
      intro a b h
      have e := congrArg (fun z=>omegaRank z.val) h
      simpa [omegaRank_pos] using e
    map_rel_iff' := fun {a b}=>omega_before_pos a b
    top := ⟨0,rfl⟩
    mem_range_iff_rel' := by
      intro a
      rcases omega_validCases a.val a.property with h|⟨n,h⟩
      · constructor
        · rintro ⟨j,hj⟩
          have eq := congrArg Subtype.val hj
          change omegaPos j=a.val at eq
          exact False.elim (omegaPos_ne j (eq.trans h))
        · intro l
          change omegaIndex.before a.val 0=true at l
          rw [h] at l
          cases l
      · exact ⟨fun _=>by change omegaIndex.before a.val 0=true; rw [h]; exact omega_pos_top n,
          fun _=>⟨n,Subtype.ext h.symm⟩⟩
  }
  change Ordinal.typein tagLT (⟨0,rfl⟩ : TagCarrier omegaIndex)=ω
  exact (Ordinal.typein_top f).trans Ordinal.type_nat_lt

/-- The nontrivial first G iterate is the ordinary collapse with top
alphabet ω; every successive finite actual G iterate strictly grows. -/
theorem omegaFirstG : omegaOrdinalSeed.G.height=
    Generalized.benchmark omegaOrdinalSeed.prependOne.height :=
  omegaOrdinalSeed.G_height

theorem omegaPrependHeight : omegaOrdinalSeed.prependOne.height=ω := by
  rw [omegaOrdinalSeed.prependHeight,omegaSeedHeight]
  exact one_add_omega0

theorem omegaFirstGExact : omegaOrdinalSeed.G.height=Full.fullBenchmark := by
  rw [omegaFirstG]
  have e : omegaOrdinalSeed.prependOne.height=ω := omegaPrependHeight
  -- Transport the positivity and countability hypotheses with the rank;
  -- the ordinary collapse itself has no choice of numerical presentation.
  let h := omegaOrdinalSeed.prependOne.height
  have q (x : Ord) (he : x=ω) [Fact (0<x)] [Countable (Generalized.Index x)] :
      Generalized.benchmark x=Full.fullBenchmark := by
    subst x
    exact benchmarkOmegaExact
  exact q h e

theorem omegaGOrbitStrict (n : Nat) :
    (omegaOrdinalSeed.G_iterate n).height<(omegaOrdinalSeed.G_iterate (n+1)).height :=
  omegaOrdinalSeed.G_iterate_strict n

#print axioms omegaSeedHeight
#print axioms omegaPrependHeight
#print axioms omegaFirstGExact
#print axioms omegaGOrbitStrict
end
end NativeLongAsk.OrderSemantic.OrbitPosition
