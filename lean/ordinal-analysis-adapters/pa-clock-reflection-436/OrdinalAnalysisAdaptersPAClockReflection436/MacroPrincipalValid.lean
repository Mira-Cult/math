import OrdinalAnalysisAdaptersPAClockReflection436.MacroEntryRank
import OrdinalAnalysisAdaptersPAClockReflection436.ProperPrincipalCases
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem impValid (a b:M)(ha:at1 formHeightPR a≠Z)(hb:at1 formHeightPR b≠Z):at1 formHeightPR (impN a b)≠Z:=by rw [formImp];exact (bPos _ _).mpr ⟨ha,hb⟩
private theorem allValid (x a:M)(ha:at1 formHeightPR a≠Z):at1 formHeightPR (allN x a)≠Z:=by rw [formAll];exact (uPos _).mpr ha
private theorem negValid (a:M)(ha:at1 formHeightPR a≠Z):at1 formHeightPR (negN a)≠Z:=by rw [formNeg];exact (uPos _).mpr ha
private theorem instValid (x a n:M)(ha:at1 formHeightPR a≠Z):at1 formHeightPR (instRaw x a n)≠Z:=by
  exact formSubHeight x _ (by rw [numeralHeight];exact Equations.nz _) a ha
private theorem k1Principal (p:M)(h:K1.family.valid p):signedValid (K1.family.principalM p):=by
  have hh:=(K1.guardExact p).mp h
  obtain ⟨n,hn,hs⟩:=belowLit 2 _ hh.1
  have hb:at1 formHeightPR (K1.Bm p)≠Z:=impValid _ _ hh.2.2.2 hh.2.2.1
  have hr:at1 formHeightPR (K1.root p)≠Z:=impValid _ _ hh.2.2.1 hb
  change signedValid (K1.principal p)
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · have e:K1.principal p=rawPos (K1.root p):=K1.principalRead p 0 (by decide) hs
    rw [e,validPos];exact hr
  · have e:K1.principal p=rawPos (K1.Bm p):=K1.principalRead p 1 (by decide) hs
    rw [e,validPos];exact hb
private theorem k2Principal (p:M)(h:RawFamily.k2.valid p):signedValid (RawFamily.k2.principalM p):=by
  have hh:=(K2.guardExact p).mp h
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ hh.1
  have a:=hh.2.2.1;have b:=hh.2.2.2.1;have c:=hh.2.2.2.2
  have va:at1 formHeightPR (K2.Am p)≠Z:=impValid _ _ a (impValid _ _ b c)
  have vb:at1 formHeightPR (K2.Bm p)≠Z:=impValid _ _ a b
  have vc:at1 formHeightPR (K2.Cm p)≠Z:=impValid _ _ a c
  have vr:at1 formHeightPR (K2.root p)≠Z:=impValid _ _ va (impValid _ _ vb vc)
  change signedValid (K2.principal p)
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · have e:K2.principal p=rawPos (K2.root p):=K2.principalRead p 0 (by decide) hs
    rw [e,validPos];exact vr
  · have e:K2.principal p=rawPos (impN (K2.Bm p) (K2.Cm p)):=K2.principalRead p 1 (by decide) hs
    rw [e,validPos];exact impValid _ _ vb vc
  · have e:K2.principal p=rawPos (K2.Cm p):=K2.principalRead p 2 (by decide) hs
    rw [e,validPos];exact vc
  · have e:K2.principal p=rawNeg (K2.Am p):=K2.principalRead p 3 (by decide) hs
    rw [e,validNeg];exact va
  · have e:K2.principal p=rawNeg (impN (argB p) (argC p)):=K2.principalRead p 4 (by decide) hs
    rw [e,validNeg];exact impValid _ _ b c
  · have e:K2.principal p=rawNeg (K2.Bm p):=K2.principalRead p 5 (by decide) hs
    rw [e,validNeg];exact vb
private theorem k3Principal (p:M)(h:RawFamily.k3.valid p):signedValid (RawFamily.k3.principalM p):=by
  have hh:=(K3.guardExact p).mp h
  obtain ⟨n,hn,hs⟩:=belowLit 4 _ hh.1
  have a:=hh.2.2.1;have b:=hh.2.2.2
  have va:at1 formHeightPR (K3.Am p)≠Z:=impValid _ _ (negValid _ b) (negValid _ a)
  have vb:at1 formHeightPR (K3.Bm p)≠Z:=impValid _ _ a b
  have vr:at1 formHeightPR (K3.root p)≠Z:=impValid _ _ va vb
  change signedValid (K3.principal p)
  have H:n=0∨n=1∨n=2∨n=3:=by omega
  rcases H with rfl|rfl|rfl|rfl
  · have e:K3.principal p=rawPos (K3.root p):=K3.principalRead p 0 (by decide) hs
    rw [e,validPos];exact vr
  · have e:K3.principal p=rawPos (K3.Bm p):=K3.principalRead p 1 (by decide) hs
    rw [e,validPos];exact vb
  · have e:K3.principal p=rawNeg (K3.Am p):=K3.principalRead p 2 (by decide) hs
    rw [e,validNeg];exact va
  · have e:K3.principal p=K3.lastPrincipal p:=K3.principalRead p 3 (by decide) hs
    rw [e,K3.lastPrincipal]
    split
    · rw [validPos];exact negValid _ b
    · rw [validNeg];exact negValid _ a
private theorem distPrincipal (p:M)(h:RawFamily.allDist.valid p):signedValid (RawFamily.allDist.principalM p):=by
  have hh:=(AllDist.guardExact p).mp h
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ hh.1
  have b:=hh.2.2.1;have c:=hh.2.2.2
  have va:at1 formHeightPR (AllDist.Am p)≠Z:=allValid _ _ (impValid _ _ b c)
  have vb:at1 formHeightPR (AllDist.Bm p)≠Z:=allValid _ _ b
  have vc:at1 formHeightPR (AllDist.Cm p)≠Z:=allValid _ _ c
  have vr:at1 formHeightPR (AllDist.root p)≠Z:=impValid _ _ va (impValid _ _ vb vc)
  change signedValid (AllDist.principal p)
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · have e:AllDist.principal p=rawPos (AllDist.root p):=AllDist.principalRead p 0 (by decide) hs
    rw [e,validPos];exact vr
  · have e:AllDist.principal p=rawPos (impN (AllDist.Bm p) (AllDist.Cm p)):=AllDist.principalRead p 1 (by decide) hs
    rw [e,validPos];exact impValid _ _ vb vc
  · have e:AllDist.principal p=rawPos (AllDist.Cm p):=AllDist.principalRead p 2 (by decide) hs
    rw [e,validPos];exact vc
  · have e:AllDist.principal p=rawNeg (AllDist.Bm p):=AllDist.principalRead p 3 (by decide) hs
    rw [e,validNeg];exact vb
  · have e:AllDist.principal p=rawNeg (AllDist.Am p):=AllDist.principalRead p 4 (by decide) hs
    rw [e,validNeg];exact va
  · have e:AllDist.principal p=rawNeg (impN (AllDist.bim p) (AllDist.cim p)):=AllDist.principalRead p 5 (by decide) hs
    rw [e,validNeg];exact impValid _ _ (instValid _ _ _ b) (instValid _ _ _ c)
private theorem vacPrincipal (p:M)(h:RawFamily.allVacuous.valid p):signedValid (RawFamily.allVacuous.principalM p):=by
  have hh:=(AllVacuous.guardExact p).mp h
  obtain ⟨n,hn,hs⟩:=belowLit 2 _ hh.1
  have b:=hh.2.2.1
  have vc:at1 formHeightPR (AllVacuous.Cm p)≠Z:=allValid _ _ b
  have vr:at1 formHeightPR (AllVacuous.root p)≠Z:=impValid _ _ b vc
  change signedValid (AllVacuous.principal p)
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · have e:AllVacuous.principal p=rawPos (AllVacuous.root p):=AllVacuous.principalRead p 0 (by decide) hs
    rw [e,validPos];exact vr
  · have e:AllVacuous.principal p=rawPos (AllVacuous.Cm p):=AllVacuous.principalRead p 1 (by decide) hs
    rw [e,validPos];exact vc
/-- Actual signed principal of all five admitted source macro states. -/
theorem sourcePrincipalValid (m:SourceMacro)(p:M)(h:m.rawFamily.valid p):signedValid (m.rawFamily.principalM p):=by
  cases m
  · exact k1Principal p h
  · exact k2Principal p h
  · exact k3Principal p h
  · exact distPrincipal p h
  · exact vacPrincipal p h
#print axioms sourcePrincipalValid
end PALogic.Spec.PA.Signed.NormalizedMacro
