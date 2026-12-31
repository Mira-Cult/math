import NativeQueryComputability.SourceWalkDerive
import NativeQueryComputability.SourceClosedEvents

/-! The executable closed Stock compiler emits precisely the constructor
event stream of the original typed compiler. -/
namespace NativeQuery.SourceWalkExact
open Z3Source Aperture.Tier Aperture.Tier.Source
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents
open NativeQuery.SourceWalkFinish NativeQuery.SourceStableMachine NativeQuery.SourceExchangePlanCode
open NativeQuery.SourceFormulaTypeComputable NativeQuery.SourceQuantifierEvents
open Aperture.Graded.PrimitiveDescent.Walk
local infixr:67 " +: " => Frame.push

theorem closedExact (n : Nat) (p : Pf) (a : Fm)
    (hp : infer (Ctx.empty n) p=some ⟨[],[a]⟩) :
    closedEvents n (proof p) (form a) = events (close n p a hp).typed := by
  have ok := OpenWf.checked hp
  have ha : a.wf (Ctx.empty n)=true :=
    (Bool.and_eq_true_iff.mp ((Bool.and_eq_true _ _).mp ok).2).1
  let Δ := Frame.start n
  have hd := deriveExact p (Ctx.empty n) ⟨[],[a]⟩ hp [(0,0)] (dual a+:Δ)
    (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.start n) (dual a))
    .nil (.add 0 rfl .nil)
  have hs := stableCodeFrame (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.start n) (jt (ty a))) a ha
  unfold closedEvents rawWalk
  have envEq : envAt (Δ:=dual a+:Δ) [(0,0)] (.nil : Ls _ []) (.add (a:=a) 0 rfl .nil) =
      (Ctx.empty n,[(0,0)],[],[0]) := rfl
  unfold W at hd
  rw [envEq] at hd
  rw [hd,hs,typeFoldExact]
  unfold realizeE
  erw [←realizeExact (stable numeric _ a ha) (derive _ _ hp) Δ .nil .nil]
  unfold close
  dsimp only
  apply eventsTameGradeHEq
  · simp [grade,Ctx.empty]
  · rfl
  · rfl
  · rfl
  · exact (cast_heq _ _).symm

#print axioms closedExact
end NativeQuery.SourceWalkExact
