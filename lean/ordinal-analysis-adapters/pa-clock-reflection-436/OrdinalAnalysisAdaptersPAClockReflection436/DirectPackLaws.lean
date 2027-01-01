import OrdinalAnalysisAdaptersPAClockReflection436.DirectBoundedLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.DirectGraph
open L2Logic.PredicateMacro (Arg)
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
private abbrev v {n:Nat}(i:Fin n):Arg n:=.var i
def packDirect {n:Nat}(a b e:Arg n):GraphMacro n:=twoG (packTwoPR (.proj 0) (.proj 1)) a b e
theorem packDirectExact {n:Nat}(a b e:Arg n)(xs:Fin n→M):
    holds (packDirect a b e) xs ↔ packTwoM (a.val xs) (b.val xs)=e.val xs := by
  rw [packDirect,holdsTwo,at2,packTwoExact,Equations.proj,Equations.proj]
  rfl
def packZeroBody :GraphMacro 3:=.imp (packDirect (v 0) (v 1) (v 2)) (lookupDirect .zero (v 2) (v 0))
def packOneBody :GraphMacro 3:=.imp (packDirect (v 0) (v 1) (v 2)) (lookupDirect (.succ .zero) (v 2) (v 1))
def packMissBody :GraphMacro 4:=.imp (andG (packDirect (v 0) (v 1) (v 2)) (ltG (.succ .zero) (v 3))) (lookupDirect (v 3) (v 2) .zero)
def packZeroLaw :GraphMacro 0:=closeG 3 packZeroBody
def packOneLaw :GraphMacro 0:=closeG 3 packOneBody
def packMissLaw :GraphMacro 0:=closeG 4 packMissBody
theorem packZeroValid: holds (M:=M) packZeroLaw Fin.elim0 := by
  rw [packZeroLaw,closeHolds]
  simp only [packZeroBody,holds,packDirectExact,lookupDirect,holdsTwo,Arg.val]
  intro xs he
  rw [←he];exact WordIndex.getZero _ _
theorem packOneValid: holds (M:=M) packOneLaw Fin.elim0 := by
  rw [packOneLaw,closeHolds]
  simp only [packOneBody,holds,packDirectExact,lookupDirect,holdsTwo,Arg.val]
  intro xs he
  rw [←he,packTwoM,WordIndex.getSucc,WordIndex.getZero]
theorem packMissValid: holds (M:=M) packMissLaw Fin.elim0 := by
  rw [packMissLaw,closeHolds]
  simp only [packMissBody,holds,holdsAnd,packDirectExact,lookupDirect,holdsTwo,holdsLt,Arg.val]
  intro xs h
  rw [←h.1,packTwoM]
  rcases casesZS (xs 3) with e|⟨j,e⟩
  · rw [e] at h
    exact False.elim (notLT (S Z) (leTrans h.2 (leZ _)))
  · rw [e,WordIndex.getSucc]
    rcases casesZS j with ej|⟨k,ej⟩
    · rw [e,ej] at h
      exact False.elim (notLT _ h.2)
    · rw [ej,WordIndex.getSucc,getNilM]
theorem packZeroDerives:Derives (L2Logic.PAOnly.erase (compile packZeroLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>packZeroValid)
theorem packOneDerives:Derives (L2Logic.PAOnly.erase (compile packOneLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>packOneValid)
theorem packMissDerives:Derives (L2Logic.PAOnly.erase (compile packMissLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>packMissValid)
#print axioms packMissDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
