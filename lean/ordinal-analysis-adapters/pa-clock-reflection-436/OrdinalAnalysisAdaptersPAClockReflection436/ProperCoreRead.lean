import OrdinalAnalysisAdaptersPAClockReflection436.ProperCoreReduceAcc
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open PALogic.Spec.PA.Signed Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def tM (p:M):M:=at1 tag p
def dM (p:M):M:=at1 dataP p
def uM (p:M):M:=at1 auxP p
def lM (p:M):M:=at1 leftP p
def rM (p:M):M:=at1 rightP p
theorem guardParamRead (p:M):at1 (guardParam endP accP) p=guardBase (endM p) (accM p) := by
  unfold guardBase at2
  unfold guardParam at1
  simp only [chooseE,oneE,incE,Equations.proj]
  rfl

/-- Exact cases of the finite numerical metadata checker. These
are concrete prior-code references for structural course recursion,
not a semantic assertion about infinitary trees. -/
inductive CoreRead (leaf:PR 1)(p:M):Prop where
  | resource : tM p=lit 1  →  (uM p=Z∨uM p=O)  → 
      p=at3 resourceAxPR (dM p) (ordM p) (uM p) → CoreRead leaf p
  | acc : tM p=lit 2  →  lM p<ₚp  →  properCore leaf (lM p)  → 
      Aperture.PRA.LiteralDiagonal.StepDown.ReceiptInfo (uM p) (ordM p)
        (appendM (ordM (lM p)) (consN Z Z)) (guardBase (endM p) (accM p))  → 
      p=actualAcc (dM p) (uM p) (lM p)  →  CoreRead leaf p
  | cut : tM p=lit 3  →  lM p<ₚp  →  rM p<ₚp  →  properCore leaf (lM p)  →  properCore leaf (rM p)  → 
      signedValid (dM p) → ordM (lM p)=ordM (rM p) →  p=logicalCutM (dM p) (lM p) (rM p)  →  CoreRead leaf p
  | invert : tM p=lit 4  →  lM p<ₚp  →  properCore leaf (lM p)  →  signedValid (dM p)  → 
      (viewTag (dM p) (uM p)=O∨viewTag (dM p) (uM p)=lit 3∨viewTag (dM p) (uM p)=lit 5)  → 
      p=logicalInvert (uM p) (dM p) (lM p) → CoreRead leaf p
  | reduce : tM p=lit 5  →  lM p<ₚp  →  rM p<ₚp  →  properCore leaf (lM p)  →  properCore leaf (rM p)  → 
      signedValid (dM p) → Z<ₚcutRank (dM p)  → 
      (viewTag (dM p) Z=lit 2∨viewTag (dM p) Z=lit 4∨viewTag (dM p) Z=lit 5)  → 
      validM (appendM (ordM (lM p)) (ordM (rM p)))=O  → 
      p=logicalReduceM (dM p) (lM p) (rM p) → CoreRead leaf p
  | elim : tM p=lit 6  →  lM p<ₚp  →  properCore leaf (lM p) → p=eliminate (lM p) → CoreRead leaf p
  | source : tM p=lit 7  →  at1 leaf p=O  →  CoreRead leaf p

theorem properCoreRead (leaf:PR 1)(p:M)(h:properCore leaf p):CoreRead leaf p := by
  have hs:=(properCoreRoster _ _).mp h
  rcases hs.2.2.2 with resource|acc|cut|inv|red|elim|src
  · simp only [resourceAxG,holdsM,eqSelf,oneBit] at resource
    unfold at1 at resource
    simp only [oneE,Equations.proj,constE,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual] at resource
    exact .resource resource.1 resource.2.2.2.1 resource.2.2.2.2.symm
  · simp only [accG,holdsM,eqSelf,oneBit,leGuard] at acc
    unfold at1 at acc
    simp only [oneE,twoE,Equations.proj,constE,Equations.zero,incOrdinal,incE,pairE,Aperture.PRA.Packed.Parametric.threeEActual] at acc
    have eq:p=actualAcc (dM p) (uM p) (lM p):=acc.2.2.2.2.2.symm
    have top:ordM p=Aperture.PRA.LiteralDiagonal.StepDown.topM (uM p):=by
      nth_rewrite 1 [eq]
      exact (actualAccFields _ _ _).2.1
    have le:Aperture.PRA.LiteralDiagonal.StepDown.baseM (uM p)≤ₚguardBase (endM p) (accM p):=by
      rw [←guardParamRead]
      have a:(Aperture.PRA.LiteralDiagonal.StepDown.baseM (uM p)=at1 (guardParam endP accP) p)∨
        Aperture.PRA.LiteralDiagonal.StepDown.baseM (uM p)<ₚat1 (guardParam endP accP) p:=acc.2.2.2.2.1
      rcases a with e|lt
      · rw [e];exact leR _
      · exact leTrans (leStep _) lt
    exact .acc acc.1 acc.2.1.1 acc.2.1.2 ⟨acc.2.2.1,top.symm,acc.2.2.2.1,le⟩ eq
  · simp only [logicalCutG,holdsM,eqSelf,oneBit] at cut
    unfold at1 at cut
    simp only [oneE,Equations.proj,constE,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual] at cut
    exact .cut cut.1 cut.2.1.1 cut.2.2.1.1 cut.2.1.2 cut.2.2.1.2 cut.2.2.2.1 cut.2.2.2.2.1 cut.2.2.2.2.2.symm
  · simp only [logicalInversionG,holdsM,eqSelf,oneBit] at inv
    unfold at1 at inv
    simp only [oneE,Equations.proj,constE,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual] at inv
    have tags:viewTag (dM p) (uM p)=O∨viewTag (dM p) (uM p)=lit 3∨viewTag (dM p) (uM p)=lit 5:=by
      have r:at1 logicalInvTag p=viewTag (dM p) (uM p):=by
        unfold logicalInvTag at1
        simp only [oneE,twoE,fE];rfl
      rw [←r]
      exact inv.2.2.2.1
    exact .invert inv.1 inv.2.1.1 inv.2.1.2 inv.2.2.1 tags inv.2.2.2.2.symm
  · simp only [logicalReductionG,holdsM,eqSelf,oneBit] at red
    unfold at1 at red
    simp only [oneE,twoE,Equations.proj,constE,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual] at red
    have tags:viewTag (dM p) Z=lit 2∨viewTag (dM p) Z=lit 4∨viewTag (dM p) Z=lit 5:=by
      have r:at1 logicalRedTag p=viewTag (dM p) Z:=by unfold logicalRedTag at1; simp only [oneE,twoE,fE,Equations.zero];rfl
      rw [←r]
      exact red.2.2.2.2.2.1
    exact .reduce red.1 red.2.1.1 red.2.2.1.1 red.2.1.2 red.2.2.1.2 red.2.2.2.1 red.2.2.2.2.1 tags red.2.2.2.2.2.2.1 red.2.2.2.2.2.2.2.symm
  · simp only [logicalEliminationG,holdsM,eqSelf] at elim
    unfold at1 at elim
    simp only [oneE,Equations.proj,constE] at elim
    exact .elim elim.1 elim.2.1.1 elim.2.1.2 elim.2.2.symm
  · simp only [checkedLeafG,holdsM,oneBit] at src
    unfold at1 at src
    simp only [Equations.proj,constE] at src
    exact .source src.1 src.2
#print axioms properCoreRead
end PALogic.Spec.PA.Signed.Preproof
