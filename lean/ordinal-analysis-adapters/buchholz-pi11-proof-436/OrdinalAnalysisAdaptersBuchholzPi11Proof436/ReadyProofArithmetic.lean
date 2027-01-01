import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOraclePrefixR
set_option autoImplicit false
set_option warningAsError true
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
theorem positiveSuccPRA (history:PR 2)(op:PR 3)(n:NTerm):
    ClauseProof history op [.arith ltSymbol [.num 0,n.succ] true] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  refine ⟨_,by simp,(ltAtomModel history op (.num 0) n.succ ν).mpr ?_⟩
  rw [modelNTermZero,modelNTermSucc]
  exact leSucc (leZ _)
theorem positiveOnePRA (history:PR 2)(op:PR 3):
    ClauseProof history op [.arith ltSymbol [.num 0,.num 1] true] := positiveSuccPRA history op (.num 0)
end ParameterFreeReaders.Buchholz.ID.Candidates
namespace ParameterFreeReaders.Buchholz.ID.ND.ReadyProof
open Candidates Aperture.Bridge PRSource
variable {B:Bank}{history:PR 2}{op:PR 3}{Γ:Sequent}{q:Formula}
def arithmetic (s:Nat)(args:List NTerm)(b:Bool)
    (h:∀ env,runtimeTruth history op s (args.map (NTerm.eval env))=b)
    (hc:ClauseProof history op [.arith s args b]):S B history op [.arith s args b]:=
  ⟨StandardProof.arithmetic s args b h,by
    intro A hA
    have eq:A=[Formula.arith s args b]:=by simpa [StandardProof.arithmetic,StandardProof.atomicRoster] using hA
    subst A
    exact hc⟩
def withGraph (parity:GraphParity (runtimeTruth history op)){n:Nat}(p:PR n)(xs:List NTerm)(hxs:xs.length=n)
    (body:D B history op (graphBody p xs::Γ.map (Formula.rename Nat.succ)) (q.rename Nat.succ)):D B history op Γ q:=
  ⟨Candidates.withGraph parity p xs hxs body.val,by
    apply withGraph_ready
    exact body.property⟩
end ParameterFreeReaders.Buchholz.ID.ND.ReadyProof
