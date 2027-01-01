import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessLocal
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.ParameterFreePathModel
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
variable {B : Bank}
theorem pairIndexModel (history : PR 2) (op : PR 3) {M : Type} [Ops M] [Model M] (v x z : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphAtom pairIndexPR [v,x] z)).holds ν ↔
      (praNTerm z).val ν=pairN ((praNTerm v).val ν) ((praNTerm x).val ν) := by
  rw [graphAtomModel history op pairIndexPR [v,x] rfl z ν]
  unfold pairIndexPR
  rw [pairE,Equations.proj,Equations.proj,modelValuationCons,modelValuationCons]
  rfl

theorem pairFamilyModelEqual (history : PR 2) (op : PR 3) (x v x' v' z : NTerm) (ρ : Nat→NTerm) :
    ModelEqualUnder history op [(graphAtom pairIndexPR [v,x] z).neg,(graphAtom pairIndexPR [v',x'] z).neg]
      (fun | 0=>x' | 1=>v' | n+2=>ρ n) (fun | 0=>x | 1=>v | n+2=>ρ n) := by
  intro M _ _ ν h i
  have h1 := h _ List.mem_cons_self
  have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have e1 := (pairIndexModel history op v x z ν).mp (Classical.byContradiction (fun hn=>h1
    ((graphAtomNegModel history op pairIndexPR [v,x] rfl z ν).mpr
      (fun he=>hn ((graphAtomModel history op pairIndexPR [v,x] rfl z ν).mpr he)))))
  have e2 := (pairIndexModel history op v' x' z ν).mp (Classical.byContradiction (fun hn=>h2
    ((graphAtomNegModel history op pairIndexPR [v',x'] rfl z ν).mpr
      (fun he=>hn ((graphAtomModel history op pairIndexPR [v',x'] rfl z ν).mpr he)))))
  have hv := congrArg Aperture.PRA.Packed.F (e2.symm.trans e1)
  have hx := congrArg Aperture.PRA.Packed.G (e2.symm.trans e1)
  rw [fstPair,fstPair] at hv
  rw [sndPair,sndPair] at hx
  cases i with
  | zero=>exact hx
  | succ i=>cases i with
    | zero=>exact hv
    | succ i=>rfl

namespace PRAReady
theorem pairFamilyTransportInst (history : PR 2) (op : PR 3) (Q : Formula) (x v x' v' z : NTerm) (ρ : Nat→NTerm) :
    PRAReady history op (Candidates.pairFamilyTransportInst (B:=B) history op Q x v x' v' z ρ) := by
  unfold Candidates.pairFamilyTransportInst
  apply PRAReady.transport
  exact pairFamilyModelEqual history op x v x' v' z ρ

theorem pairFamilyTransport (history : PR 2) (op : PR 3) (Q : Formula) (x v x' v' z : NTerm) :
    PRAReady history op (Candidates.pairFamilyTransport (B:=B) history op Q x v x' v' z) := by
  unfold Candidates.pairFamilyTransport
  apply PRAReady.transport
  exact pairFamilyModelEqual history op x v x' v' z NTerm.var
#print axioms pairFamilyTransportInst
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates
