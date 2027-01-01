import OrdinalAnalysisAdaptersBuchholzPi11Proof436.EnvironmentClausePRA
import ParameterFreeReadersCoding.RuntimeAtomPR
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
def packM : List M→M
  | []=>Z
  | a::l=>consN a (packM l)
theorem packPRListM {n : Nat} (ps : List (PR n)) (v : Fin n→M) :
    eval (packPRList ps) v=packM (ps.map (fun p=>eval p v)) := by
  induction ps with
  | nil=>exact Equations.zero v
  | cons p ps ih=>
    simp only [packPRList,List.map_cons,packM]
    rw [incE,pairE,ih]
    rfl
theorem atPRM {n : Nat} (p : PR n) (i : Nat) (v : Fin n→M) :
    eval (atPR p i) v=slot (modelNumeral i) (eval p v) := by
  unfold atPR
  rw [twoE,constantM]
  change at2 ND.pathLookupPR _ _ = _
  rw [pathLookupM]
theorem argPRM {n : Nat} (v : Fin n→M) (i : Nat) (h : i<n) :
    eval (argPR n i) v=v ⟨i,h⟩ := by
  unfold argPR
  rw [dite_eq_left h,Equations.proj]
theorem stepAtomM (history : PR 2) (op : PR 3) (c x d : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith stepSymbol [c,x,d] true)).holds ν ↔
      at2 (ParameterFreeReaders.Numeric.runtimePR op) ((praNTerm x).val ν) ((praNTerm d).val ν)=S ((praNTerm c).val ν) := by
  unfold praLiteral praArithAtom
  simp only [ite_true,Aperture.PRA.Object.Fm.holds,Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero]
  change eval (runtimeExtraPR history op 15 3) _ = Aperture.PRA.O ↔ _
  change eval (eqBit (two (ParameterFreeReaders.Numeric.runtimePR op) (argPR 3 1) (argPR 3 2)) (inc (argPR 3 0))) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,twoE,incE,argPRM _ _ (by decide),argPRM _ _ (by decide),argPRM _ _ (by decide)]
  rfl
#print axioms stepAtomM
end ParameterFreeReaders.Buchholz.ID.Candidates
