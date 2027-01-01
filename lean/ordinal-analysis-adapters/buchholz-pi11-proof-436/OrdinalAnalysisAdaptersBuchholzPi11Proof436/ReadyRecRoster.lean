import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRecS
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
open ParameterFreeReaders.Numeric (field)
variable {B : Bank} {truth : Nat→List Nat→Bool} {Γ ps : Sequent}
def DerivationRoster.ready (history : PR 2) (op : PR 3) {ps : Sequent} : DerivationRoster B truth Γ ps→Prop
  | .nil=>True
  | .cons d ds=>PRAReady history op d ∧ ds.ready history op

theorem DerivationRoster.get_ready (r : DerivationRoster B truth Γ ps) (q : Formula) (h : q∈ps)
    (history : PR 2) (op : PR 3) (hr : r.ready history op) :
    PRAReady history op (r.get q h) := by
  induction r with
  | nil=>contradiction
  | cons d ds ih=>
    have hBoth := hr
    change PRAReady history op d ∧ ds.ready history op at hBoth
    simp only [DerivationRoster.get]
    split
    · rename_i e; subst q
      exact hBoth.1
    · exact ih _ hBoth.2

theorem useRoster_ready {q : Formula}
    (d : StandardProof B truth (q::ps.map Formula.neg)) (r : DerivationRoster B truth Γ ps)
    (history : PR 2) (op : PR 3) (hd : PRAReady history op d) (hr : r.ready history op) :
    PRAReady history op (useRoster d r) :=
  useSequent_ready _ _ _ _ _ hd (fun a ha=>r.get_ready a ha _ _ hr)

namespace PRAReady
theorem numeralPayloadGraph (history : PR 2) (p : PR 3) (v n : NTerm) :
    PRAReady history p (Candidates.numeralPayloadGraph (B:=B) history p v n) := by
  intro A ha
  have eq : A=[graphAtom numeralPR [n] v,.arith 1 [v] false,(graphAtom numeralPayload [v] n).neg] := by
    simpa [Candidates.numeralPayloadGraph,StandardProof.atomicRoster,id,Formula.neg] using ha
  subst A
  apply arithmeticImpModel history p _ [.arith 1 [v] true,graphAtom numeralPayload [v] n]
    (by trivial) (by simp [Formula.arithmeticLiteral,graphAtom])
  intro M _ _ ν h
  have hv:=(numeralAtomModel history p v ν).mp (h _ List.mem_cons_self)
  have hn:=(graphAtomModel history p numeralPayload [v] rfl n ν).mp (h _ (by simp))
  unfold numeralPayload at hn
  rw [fieldM,Equations.proj,modelValuationCons] at hn
  change (praNTerm n).val ν=slot (modelNumeral 1) ((praNTerm v).val ν) at hn
  rw [numeralPR]
  apply (constructorGuardModel history p 0 1 [n] rfl v ν).mpr
  change (praNTerm v).val ν=packM [modelNumeral 0,(praNTerm n).val ν]
  rw [hn]
  exact hv
#print axioms numeralPayloadGraph
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates
