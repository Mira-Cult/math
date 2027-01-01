import OrdinalAnalysisAdaptersPAClockReflection436.MacroSourceEntry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
namespace PALogic.Spec.PA.Signed.MacroPrefix.SourceMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- The saved numeral of every actual continuation is either zero,
the current physical reply, or the previously stored reply. -/
theorem savedStep (m:SourceMacro)(p i N:M)(h:m.rawFamily.valid p)(old:saved p≤ₚN)(hi:i≤ₚN)(t:F (m.rawFamily.stepM p i)=Z):
    saved (G (m.rawFamily.stepM p i))≤ₚN:=by
  cases m
  · change F (K1.advance p i)=Z at t
    change saved (G (K1.advance p i))≤ₚN
    obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((K1.guardExact p).mp h).1
    have H:n=0∨n=1:=by omega
    rcases H with rfl|rfl
    · have e:K1.advance p i=pairN Z (K1.cont p):=K1.advanceRead p i 0 (by decide) hs
      rw [e,sndPair,K1.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact leZ _
    · have e:K1.advance p i=pairN O (K1.exit p i):=K1.advanceRead p i 1 (by decide) hs
      rw [e,fstPair] at t;exact False.elim (Equations.nz _ t)
  · change F (K2.advance p i)=Z at t
    change saved (G (K2.advance p i))≤ₚN
    obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((K2.guardExact p).mp h).1
    have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl
    · have e:K2.advance p i=pairN Z (K2.cont p 1):=K2.advanceRead p i 0 (by decide) hs
      rw [e,sndPair,K2.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact leZ _
    · have e:K2.advance p i=pairN Z (K2.cont p 2):=K2.advanceRead p i 1 (by decide) hs
      rw [e,sndPair,K2.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact leZ _
    · have e:K2.advance p i=pairN Z (K2.cont p 3):=K2.advanceRead p i 2 (by decide) hs
      rw [e,sndPair,K2.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact leZ _
    · have e:K2.advance p i=(if i=Z then pairN O (K2.exit p i (argA p)) else pairN Z (K2.cont p 4)):=K2.advanceRead p i 3 (by decide) hs
      by_cases z:i=Z
      · rw [e,ite_eq_left z,fstPair] at t;exact False.elim (Equations.nz _ t)
      · rw [e,ite_eq_right z,sndPair,K2.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact leZ _
    · have e:K2.advance p i=(if i=Z then pairN Z (K2.cont p 5) else pairN O (K2.exit p i (argC p))):=K2.advanceRead p i 4 (by decide) hs
      by_cases z:i=Z
      · rw [e,ite_eq_left z,sndPair,K2.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact leZ _
      · rw [e,ite_eq_right z,fstPair] at t;exact False.elim (Equations.nz _ t)
    · have e:K2.advance p i=pairN O (K2.exit p i (if i=Z then argA p else argB p)):=K2.advanceRead p i 5 (by decide) hs
      rw [e,fstPair] at t;exact False.elim (Equations.nz _ t)
  · change F (K3.advance p i)=Z at t
    change saved (G (K3.advance p i))≤ₚN
    obtain ⟨n,hn,hs⟩:=belowLit 4 _ ((K3.guardExact p).mp h).1
    have H:n=0∨n=1∨n=2∨n=3:=by omega
    rcases H with rfl|rfl|rfl|rfl
    · have e:K3.advance p i=pairN Z (K3.cont p 1 Z):=K3.advanceRead p i 0 (by decide) hs
      rw [e,sndPair,K3.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact leZ _
    · have e:K3.advance p i=pairN Z (K3.cont p 2 Z):=K3.advanceRead p i 1 (by decide) hs
      rw [e,sndPair,K3.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact leZ _
    · have e:K3.advance p i=pairN Z (K3.cont p 3 i):=K3.advanceRead p i 2 (by decide) hs
      rw [e,sndPair,K3.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact hi
    · have e:K3.advance p i=pairN O (K3.exit p i (if saved p=Z then argB p else argA p)):=K3.advanceRead p i 3 (by decide) hs
      rw [e,fstPair] at t;exact False.elim (Equations.nz _ t)
  · change F (AllDist.advance p i)=Z at t
    change saved (G (AllDist.advance p i))≤ₚN
    obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((AllDist.guardExact p).mp h).1
    have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl
    · have e:AllDist.advance p i=pairN Z (AllDist.cont p 1 Z):=AllDist.advanceRead p i 0 (by decide) hs
      rw [e,sndPair,AllDist.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact leZ _
    · have e:AllDist.advance p i=pairN Z (AllDist.cont p 2 Z):=AllDist.advanceRead p i 1 (by decide) hs
      rw [e,sndPair,AllDist.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact leZ _
    · have e:AllDist.advance p i=pairN Z (AllDist.cont p 3 i):=AllDist.advanceRead p i 2 (by decide) hs
      rw [e,sndPair,AllDist.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact hi
    · have e:AllDist.advance p i=pairN Z (AllDist.cont p 4 (saved p)):=AllDist.advanceRead p i 3 (by decide) hs
      rw [e,sndPair,AllDist.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact old
    · have e:AllDist.advance p i=pairN Z (AllDist.cont p 5 (saved p)):=AllDist.advanceRead p i 4 (by decide) hs
      rw [e,sndPair,AllDist.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact old
    · have e:AllDist.advance p i=pairN O (AllDist.exit p i (if i=Z then AllDist.bim p else AllDist.cim p)):=AllDist.advanceRead p i 5 (by decide) hs
      rw [e,fstPair] at t;exact False.elim (Equations.nz _ t)
  · change F (AllVacuous.advance p i)=Z at t
    change saved (G (AllVacuous.advance p i))≤ₚN
    obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((AllVacuous.guardExact p).mp h).1
    have H:n=0∨n=1:=by omega
    rcases H with rfl|rfl
    · have e:AllVacuous.advance p i=pairN Z (AllVacuous.cont p):=AllVacuous.advanceRead p i 0 (by decide) hs
      rw [e,sndPair,AllVacuous.cont,(macroFields _ _ _ _ _ _).2.2.2.2.2];exact leZ _
    · have e:AllVacuous.advance p i=pairN O (AllVacuous.exit p i):=AllVacuous.advanceRead p i 1 (by decide) hs
      rw [e,fstPair] at t;exact False.elim (Equations.nz _ t)

theorem rawEntrySaved (m:SourceMacro)(f e w:M):saved (at3 m.rawEntryPR f e w)=Z:=by
  cases m
  all_goals unfold rawEntryPR K1.entryPR K2.entryPR K3.entryPR AllDist.entryPR AllVacuous.entryPR at3
  all_goals rw [macroNodeRead]
  all_goals exact ((macroFields _ _ _ _ _ _).2.2.2.2.2).trans (Equations.zero _)
#print axioms savedStep
end PALogic.Spec.PA.Signed.MacroPrefix.SourceMacro
