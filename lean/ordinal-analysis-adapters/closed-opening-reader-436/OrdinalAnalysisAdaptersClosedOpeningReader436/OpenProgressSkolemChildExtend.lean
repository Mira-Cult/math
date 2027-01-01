import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemForward
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemNodes
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 100000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSkolemChildExtend : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemChildExtend : Model M := modelPRA parity s
local notation "E" => @Aperture.PRA.eval M (modelOps parity s)
local notation "F1" => @Aperture.PRA.Packed.F M (modelOps parity s)
local notation "G1" => @Aperture.PRA.Packed.G M (modelOps parity s)

/-- Exact extension guard for an actual tagged node and one additional
packed cell. This computation is independent of the chosen row bank
or the logical matrix. -/
theorem childExtendGuard (k : Nat) (z x v : M)
    (ht : F1 x=lit k) (hp : F1 (G1 x)=z) :
    let w := G1 (G1 x)
    let y := pairN (lit k) (pairN z (pathPush parity s w v))
    E (childShapePR k) (vec2 parity s y x)=Aperture.PRA.O := by
  let w := G1 (G1 x)
  let w' := pathPush parity s w v
  let y := pairN (lit k) (pairN z w')
  change E (childShapePR k) (vec2 parity s y x)=Aperture.PRA.O
  apply (childShapeRead k _).mpr
  change F1 y=lit k ∧ F1 x=lit k ∧ F1 (G1 y)=F1 (G1 x) ∧
    G1 (G1 y)=E (appendOne (nodeWord (.proj 1))
      (lookup (nodeWord (.proj 0)) (len (nodeWord (.proj 1))))) (vec2 parity s y x)
  refine ⟨fstPair _ _,ht,?_,?_⟩
  · rw [show G1 y=pairN z w' from sndPair _ _,fstPair,hp]
  · rw [appendOneEval,lookupEval,forwardLenEval,nodeWordEval,nodeWordEval,Equations.proj,Equations.proj]
    change G1 (G1 y)=pathPush parity s w (slot (width w) (G1 (G1 y)))
    rw [show G1 y=pairN z w' from sndPair _ _,sndPair]
    change w'=pathPush parity s w (slot (width w) w')
    rw [pathPushLast parity s w v]

/-- An actual valid word and its one-cell valid extension give the
literal child formula without a semantic side condition. -/
theorem childExtendRead (i k : Nat) (p : Prenex.Form) (X : M→Prop) (z x v : M) (ρ : Nat→M)
    (ht : F1 x=lit k) (hp : F1 (G1 x)=z)
    (hold : modelValid parity s i p (G1 (G1 x)) z)
    (hnew : modelValid parity s i p (pathPush parity s (G1 (G1 x)) v) z) :
    s.evalWith ES HE i X (treeChild i k p)
      (Seed.bindEnv (show M from pairN (lit k) (pairN z (pathPush parity s (G1 (G1 x)) v))) (Seed.bindEnv x ρ)) := by
  let w := G1 (G1 x)
  let w' := pathPush parity s w v
  let y := pairN (lit k) (pairN z w')
  apply (treeChildRead parity s i k p X (Seed.bindEnv y (Seed.bindEnv x ρ))).mpr
  change oneM parity s=E (childShapePR k) (vec2 parity s y x) ∧
    modelValid parity s i p (E (nodeWord (.proj 0)) (fun _=>y)) (E (nodeParameter (.proj 0)) (fun _=>y)) ∧
    modelValid parity s i p (E (nodeWord (.proj 0)) (fun _=>x)) (E (nodeParameter (.proj 0)) (fun _=>x))
  refine ⟨?_,?_,?_⟩
  · rw [modelOneEq]
    exact (childExtendGuard parity s k z x v ht hp).symm
  · rw [nodeWordEval,nodeParameterEval,Equations.proj]
    simpa only [y,fstPair,sndPair] using hnew
  · rw [nodeWordEval,nodeParameterEval,Equations.proj,hp]
    exact hold

#print axioms childExtendGuard
#print axioms childExtendRead
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
