import OrdinalAnalysisMathlib.EffectiveSimulation
import OrdinalAnalysisMathlib.EffectiveOrder

set_option autoImplicit false
namespace OrdinalAnalysisMathlib.EffectiveRanks
open OrdinalAnalysis EffectivePosition Ordinal

/-- The actual requested addresses and final index encode a complete
strategy action; the unused numerical field at request time is zero.
This raw encoding has a standard Primcodable product representation. -/
def fullAction {lt : Nat→Nat→Prop} (S : (ReadingAdversary.batchProblem lt).Strategy)
    (t : (ReadingAdversary.batchProblem lt).Transcript) : Option (List Nat)×Nat :=
  match S t with
  | .request q => (some q.val,0)
  | .answer i => (none,i)

theorem fullAction_requests {lt : Nat→Nat→Prop}
    (S : (ReadingAdversary.batchProblem lt).Strategy)
    (t : (ReadingAdversary.batchProblem lt).Transcript) :
    (fullAction S t).1=rawAction S t := by
  unfold fullAction rawAction
  cases S t <;> rfl

/-- Relative-computability realization on raw finite receipts: the
supplied oracle-computable function returns the whole action, not only
the addresses. This is an independently fixed strategy code contract. -/
def OracleComputableStrategy {lt : Nat→Nat→Prop} (O : Set (Nat→.Nat))
    (S : (ReadingAdversary.batchProblem lt).Strategy) : Prop :=
  ∃ G : RawTrace→(Option (List Nat)×Nat), ComputableIn O G ∧
    ∀ t, G (erase t)=fullAction S t

theorem finiteRankComputableBound {O : Set (Nat→.Nat)}
    {lt : Nat→Nat→Prop} [DecidableRel lt]
    (hc : Computable₂ (fun x y => decide (lt x y)))
    (D : Copy lt) (S : (ReadingAdversary.batchProblem lt).Strategy)
    (H : (ReadingAdversary.batchProblem lt).Correct S)
    (F : RawTrace→Option (List Nat)) (spec : ∀ t, F (erase t)=rawAction S t)
    (hF : ComputableIn O F)
    (fin : ReadingRanks.strategyRank lt S []<Ordinal.omega0) :
    ∃ b : Nat→Nat, ComputableIn O b ∧ ∀ x, x≠D.top → D.position x≤b x := by
  obtain ⟨r,e⟩ := Ordinal.lt_omega0.mp fin
  exact finiteDepthComputableBound hc D S H F spec hF r (rank_depth S H r e.le)

/-- Actual ω+1 effective necessity, with genuine finite ordinal rank
and a computational realization of the complete strategy action. -/
theorem omegaPlusOneNecessity {O : Set (Nat→.Nat)}
    {lt : Nat→Nat→Prop} [DecidableRel lt] [IsWellOrder Nat lt]
    (order : Ordinal.type lt=Ordinal.omega0+1)
    (hc : Computable₂ (fun x y => decide (lt x y)))
    (S : (ReadingAdversary.batchProblem lt).Strategy)
    (H : (ReadingAdversary.batchProblem lt).Correct S)
    (effective : OracleComputableStrategy O S)
    (fin : ReadingRanks.strategyRank lt S []<Ordinal.omega0) :
    ∃ b : Nat→Nat, ComputableIn O b ∧
      ∀ x, x≠omegaTop lt order → omegaPosition lt order x≤b x := by
  obtain ⟨G,hG,spec⟩ := effective
  let F := fun t => (G t).1
  have fC : ComputableIn O F :=
    RelativeComputability.comp ComputableIn.fst hG
  have fS : ∀ t, F (erase t)=rawAction S t := by
    intro t
    change (G (erase t)).1=_
    rw [spec,fullAction_requests]
  exact finiteRankComputableBound hc (actualOmegaCopy lt order) S H F fS fC fin

#print axioms finiteRankComputableBound
#print axioms omegaPlusOneNecessity
end OrdinalAnalysisMathlib.EffectiveRanks
