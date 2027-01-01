import OrdinalAnalysisAdaptersPAClockReflection436.SourceMacroBudget
import OrdinalAnalysisAdaptersPAClockReflection436.K1Macro
import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMacroSiblings
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}

inductive SourceMacro where
  | k1 | k2 | k3 | allDist | allVacuous
  deriving DecidableEq
namespace SourceMacro
def sourceTag : SourceMacro→Nat
  | .k1=>2 | .k2=>3 | .k3=>4 | .allDist=>5 | .allVacuous=>6
def rawFamily : SourceMacro→RawFamily
  | .k1=>K1.family | .k2=>RawFamily.k2 | .k3=>RawFamily.k3 | .allDist=>RawFamily.allDist | .allVacuous=>RawFamily.allVacuous
def rawEntryPR : SourceMacro→PR 3
  | .k1=>K1.entryPR | .k2=>K2.entryPR | .k3=>K3.entryPR | .allDist=>AllDist.entryPR | .allVacuous=>AllVacuous.entryPR
def entryPR (m:SourceMacro):PR 3:=NormalizedMacro.normal m.rawEntryPR .zero
def entryM (m:SourceMacro)(f e w:M):M:=at3 m.entryPR f e w

theorem law (m:SourceMacro):Law m.rawFamily M:=by
  cases m
  · exact K1.law
  · exact k2Law
  · exact k3Law
  · exact allDistLaw
  · exact allVacuousLaw

theorem stable (m:SourceMacro):Stable m.rawFamily M:=by
  cases m
  · refine ⟨?_,?_⟩
    · intro p i j h;change K1.family.tagM p i=K1.family.tagM p j;rw [K1.tagExact p i h,K1.tagExact p j h]
    · intro p i j h t;change at2 PR.zero p i=at2 PR.zero p j;unfold at2;rw [Equations.zero,Equations.zero]
  · exact k2Stable
  · exact k3Stable
  · exact allDistStable
  · exact allVacuousStable

theorem rawEntryStage (m:SourceMacro)(f e w:M):stage (at3 m.rawEntryPR f e w)=Z:=by
  cases m
  all_goals unfold rawEntryPR K1.entryPR K2.entryPR K3.entryPR AllDist.entryPR AllVacuous.entryPR at3
  all_goals rw [macroNodeRead,Equations.zero]
  all_goals exact (macroFields _ _ _ _ _ _).1

theorem rawEntryValid (m:SourceMacro)(d f e w:M)(h:VProof d f)(tag:F (G d)=lit m.sourceTag)(hm:member (rawPos (ground (G f) e)) w):
    let p:=at3 m.rawEntryPR f e w
    m.rawFamily.valid p∧m.rawFamily.endM p=w∧m.rawFamily.principalM p=rawPos (ground (G f) e):=by
  cases m
  · exact K1.entryValid d f e w h tag hm
  · exact K2.entryValid d f e w h tag hm
  · exact K3.entryValid d f e w h tag hm
  · exact AllDist.entryValid d f e w h tag hm
  · exact AllVacuous.entryValid d f e w h tag hm

theorem rawEntryMarked (m:SourceMacro)(f e w:M):m.rawFamily.marked (at3 m.rawEntryPR f e w) Z:=by
  cases m
  · exact constantMarked _ rfl _ _
  · exact constantMarked _ rfl _ _
  · exact constantMarked _ rfl _ _
  · change RawFamily.allDist.marked (at3 AllDist.entryPR f e w) Z
    apply (allDistMarked _ _).mpr
    have z:stage (at3 AllDist.entryPR f e w)=Z:=rawEntryStage .allDist f e w
    rw [z];intro e';rcases e' with e'|e'
    · exact False.elim (litNe 0 3 (by decide) e')
    · exact False.elim (litNe 0 4 (by decide) e')
  · exact constantMarked _ rfl _ _

theorem entryExact (m:SourceMacro)(f e w:M):entryM m f e w=NormalizedMacro.normalM (at3 m.rawEntryPR f e w) Z:=by unfold entryM entryPR at3;rw [NormalizedMacro.normalRead,Equations.zero]

theorem entryValid (m:SourceMacro)(d f e w:M)(h:VProof d f)(tag:F (G d)=lit m.sourceTag)(hm:member (rawPos (ground (G f) e)) w):
    NormalizedMacro.Valid m.rawFamily (entryM m f e w)∧NormalizedMacro.endM m.rawFamily (entryM m f e w)=w:=by
  obtain ⟨v,endEq,pr⟩:=rawEntryValid m d f e w h tag hm
  rw [entryExact]
  exact ⟨NormalizedMacro.normalValid _ _ _ v (rawEntryMarked m f e w),by rw [NormalizedMacro.endNormal,endEq,appendZero]⟩

theorem rawEntryCount (m:SourceMacro)(d f e w:M)(h:VProof d f)(tag:F (G d)=lit m.sourceTag)(hm:member (rawPos (ground (G f) e)) w):
    m.rawFamily.countM (at3 m.rawEntryPR f e w)=macroCountM (ground (G f) e) Z:=by
  obtain ⟨_,_,pr⟩:=rawEntryValid m d f e w h tag hm
  have st:=rawEntryStage m f e w
  cases m
  · change K1.count (at3 K1.entryPR f e w)=_
    have ep:K1.principal (at3 K1.entryPR f e w)=rawPos (K1.root (at3 K1.entryPR f e w)):=K1.principalRead _ 0 (by decide) st
    change K1.principal (at3 K1.entryPR f e w)=_ at pr
    have r:=congrArg G (ep.symm.trans pr);rw [rawPos,rawPos,sndPair,sndPair] at r
    change stage (at3 K1.entryPR f e w)=Z at st
    rw [K1.countRead,r,st]
  · change K2.count (at3 K2.entryPR f e w)=_
    have ep:K2.principal (at3 K2.entryPR f e w)=rawPos (K2.root (at3 K2.entryPR f e w)):=K2.principalRead _ 0 (by decide) st
    change K2.principal (at3 K2.entryPR f e w)=_ at pr
    have r:=congrArg G (ep.symm.trans pr);rw [rawPos,rawPos,sndPair,sndPair] at r
    change stage (at3 K2.entryPR f e w)=Z at st
    rw [K2.countRead,r,st]
  · change K3.count (at3 K3.entryPR f e w)=_
    have ep:K3.principal (at3 K3.entryPR f e w)=rawPos (K3.root (at3 K3.entryPR f e w)):=K3.principalRead _ 0 (by decide) st
    change K3.principal (at3 K3.entryPR f e w)=_ at pr
    have r:=congrArg G (ep.symm.trans pr);rw [rawPos,rawPos,sndPair,sndPair] at r
    change stage (at3 K3.entryPR f e w)=Z at st
    rw [K3.countRead,r,st]
  · change AllDist.count (at3 AllDist.entryPR f e w)=_
    have ep:AllDist.principal (at3 AllDist.entryPR f e w)=rawPos (AllDist.root (at3 AllDist.entryPR f e w)):=AllDist.principalRead _ 0 (by decide) st
    change AllDist.principal (at3 AllDist.entryPR f e w)=_ at pr
    have r:=congrArg G (ep.symm.trans pr);rw [rawPos,rawPos,sndPair,sndPair] at r
    change stage (at3 AllDist.entryPR f e w)=Z at st
    rw [AllDist.countRead,r,st]
  · change AllVacuous.count (at3 AllVacuous.entryPR f e w)=_
    have ep:AllVacuous.principal (at3 AllVacuous.entryPR f e w)=rawPos (AllVacuous.root (at3 AllVacuous.entryPR f e w)):=AllVacuous.principalRead _ 0 (by decide) st
    change AllVacuous.principal (at3 AllVacuous.entryPR f e w)=_ at pr
    have r:=congrArg G (ep.symm.trans pr);rw [rawPos,rawPos,sndPair,sndPair] at r
    change stage (at3 AllVacuous.entryPR f e w)=Z at st
    rw [AllVacuous.countRead,r,st]

theorem entryBudget (m:SourceMacro)(d f e w D:M)(h:VProof d f)(tag:F (G d)=lit m.sourceTag)(hm:member (rawPos (ground (G f) e)) w)(hd:G d≤ₚD):
    S (NormalizedMacro.tailM m.rawFamily (entryM m f e w))≤ₚcrossBudget D:=by
  rw [entryExact,NormalizedMacro.tailNormal,rawEntryCount m d f e w h tag hm]
  exact scaledReserve _ _ _ (sourceLogicalSize d f e D h hd) (leR _)
#print axioms entryValid
#print axioms entryBudget
end SourceMacro
end PALogic.Spec.PA.Signed.MacroPrefix
