import ArithmeticCalculus.LiteralCutObstruction
import OrdinalAnalysis.Capability.SourceTransport
import OrdinalAnalysis.Capability.Reduction
/-! With literal cut-free Stock normalization fixed as source grammar,
terminal lifting and source normalization reflection cannot both hold
for a successful normalized run of the exhibited source theorem. -/
set_option autoImplicit false
namespace Z3Source.LiteralCutObstruction
open OrdinalAnalysis Operational Capability.Reduction

def source (S : Signature) : TransportSource S where
  Proof := Pf
  Judgment := Seq
  admitted p := (infer Ctx.z2 p).isSome = true
  contradiction p := infer Ctx.z2 p = some ⟨[],[]⟩
  infer := infer Ctx.z2
  normal p q := infer Ctx.z2 p = infer Ctx.z2 q ∧ cutFree q = true
  ordinaryWitness := ⟨acceptedProof,⟨[],[atom]⟩,by rw [accepted]; rfl,accepted⟩

theorem noJointTerminalTransport {S : Signature} (T : Target S) (M : Machine S)
    (F : SourceTranslation (source S))
    (term : TerminalNormalization T M) (x : S.State) (q : S.Source)
    (invariant : M.invariant (F.proof acceptedProof) x)
    (finished : T.finished (M.view x) q) :
    ¬ (SourceTerminalLift (source S) T M F ∧ SourceNormalizationReflected (source S) T F) := by
  intro ⟨lift,reflect⟩
  have admit : (source S).admitted acceptedProof := by change (infer Ctx.z2 acceptedProof).isSome = true; rw [accepted]; rfl
  obtain ⟨p,hp⟩ := lift acceptedProof x q admit invariant finished
  obtain ⟨eq,cf⟩ := reflect acceptedProof p admit (term (F.proof acceptedProof) x (F.proof p) invariant hp)
  have e : infer Ctx.z2 p = some ⟨[],[atom]⟩ := eq.symm.trans accepted
  rw [noCutFreeProof p e] at cf
  contradiction

#print axioms noJointTerminalTransport
end Z3Source.LiteralCutObstruction
