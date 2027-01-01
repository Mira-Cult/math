import NativeQueryComputability.GeneratedCutFormulaComputability
import NativeQueryComputability.SourceClosedExact
import NativeQueryComputability.LegacyOracle
import NativeQueryComputability.SourceEventPrune

/-! Generic accepted Stock proof code to original native reader code. -/
namespace NativeQuery.ExactReaderMachine
open Aperture Aperture.Code Aperture.Batch Aperture.Bridge Aperture.ComputabilityBridge Aperture.Graded.PrimitiveDescent.Index
open Aperture.Graded.PrimitiveDescent.Walk (form proof)
open NativeCertificateSearch Z3Source
open NativeQuery.SourceWalkExact NativeQuery.SourceEventPrune
open NativeQuery.LegacyOracleEvents NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents
open NativeQuery.NativeChronologicalOracle
open NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open Nat.Partrec.Code
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
noncomputable section
def normalizedProof (j : Nat) := unary DescentReview.Q.normProof j

theorem normalizedProofPrim : Primrec normalizedProof := by
  exact (unaryPrim DescentReview.Q.normProof).of_eq fun j=>by unfold normalizedProof unary; congr 1; funext i; exact Fin.cases rfl (fun x=>x.elim0) i

theorem normalizedProofExact (j : Nat) : normalizedProof j=proof (decodedProof j) :=
  DescentReview.Q.normProof_ok j (j+1) (Nat.lt_succ_self _)

variable {A : Type} [Primcodable A]
variable (k : A→Nat) (p : A→PR 2) (j : A→Nat)
variable (accepted : ∀ a, Accepts (k a) (p a) (j a))

def suppliedInput (a : A) : Aperture.Tier.Source.Target.Input (k a) :=
  ⟨p a,decodedProof (j a),accepted a⟩

def eventSource (a : A) : Events :=
  closedEvents (k a) (normalizedProof (j a)) (NativeQuery.GoalEnvelope.woCode (form (Aperture.Formula.formula (p a))))

attribute [local irreducible] closedEvents normalizedProof NativeQuery.GoalEnvelope.woCode
set_option maxHeartbeats 500000 in
theorem eventSourceComputable (hk : Computable k) (hp : SyntaxPR p) (hj : Computable j) :
    Computable (eventSource k p j) := by
  have hn : Computable (fun a : A => normalizedProof (j a)) :=
    normalizedProofPrim.to_comp.comp hj
  have hf : Computable (fun a : A => form (Aperture.Formula.formula (p a))) := NativeQuery.FormulaMachine.formulaComputableOfSerial p hp.to_comp
  have hw : Computable (fun a : A => NativeQuery.GoalEnvelope.woCode (form (Aperture.Formula.formula (p a)))) :=
    NativeQuery.GoalEnvelope.woCodePR.to_comp.comp hf
  have hargs : Computable (fun a : A => (k a, normalizedProof (j a), NativeQuery.GoalEnvelope.woCode (form (Aperture.Formula.formula (p a))))) :=
    hk.pair (hn.pair hw)
  exact closedEventsComputable.comp hargs

attribute [local semireducible] closedEvents normalizedProof NativeQuery.GoalEnvelope.woCode

omit [Primcodable A] in
theorem eventSourceExact (a : A) : eventSource k p j a=events (Aperture.Tier.Source.Target.proofTerm (suppliedInput k p j accepted a)).typed := by
  unfold eventSource suppliedInput
  erw [normalizedProofExact,NativeQuery.GoalEnvelope.woCodeExact]
  erw [closedExact _ _ _ (accepted a)]
  rfl

theorem readerCodeComputable (hk : Computable k) (hp : SyntaxPR p) (hj : Computable j) :
    Computable (fun a=>tCode (proofReader (suppliedInput k p j accepted a)).term) := by
  obtain ⟨c,hc⟩ := fromClosedEventsMachine
  have e : Computable (fun a=>Encodable.encode (serial (p a), k a-2,eventSource k p j a)) :=
    Computable.encode.comp (hp.to_comp.pair ((Primrec.nat_sub.to_comp.comp hk (Computable.const 2)).pair
      (eventSourceComputable k p j hk hp hj)))
  have he : Partrec (fun a=>eval c (Encodable.encode (serial (p a), k a-2,eventSource k p j a))) :=
    eval_part.comp (Computable.const c) e
  apply he.of_eq_tot
  intro a
  rw [eventSourceExact k p j accepted a]
  erw [hc (suppliedInput k p j accepted a)]
  exact Part.mem_some _

end
end NativeQuery.ExactReaderMachine
