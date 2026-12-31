import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.NumericRosterHost
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutHost
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before
variable (K : Codes) (G : Grammar K)

def rowF (d : Nat) : OrderFunctor.{0} := OrderFunctor.indexedSum (RelationalOrder.finite (d+1)) (fun g=>payloadF g.down.val (d-g.down.val))
def rowD (d : Nat) : Capability.Operator.DilatorSpec (rowF d) :=
  Capability.Operator.DilatorSpec.indexedSum (finite_wf (d+1)) (fun g=>payloadD g.down.val (d-g.down.val))
abbrev RowLabel (d : Nat) := ((rowF d).obj (A1 K G)).Carrier

def rowEncode (d : Nat) (w : RowLabel K G d) : Nat :=
  blockCode d w.1.down (payloadEncode K G w.1.down.val (d-w.1.down.val) w.2)

theorem rowBlock (d : Nat) (g : Fin (d+1)) :
    Codes.prefixed (Codes.history (min g.val d) (d-min g.val d)) Codes.empty = block g.val (d-g.val) := by
  rw [Nat.min_eq_left (by omega)]

theorem rowValid (d : Nat) (w : RowLabel K G d) :
    at2 ((Codes.diagonalRow d).valid (rbase K)) 0 (rowEncode K G d w)=1 := by
  rcases w with ⟨i,x⟩
  unfold rowEncode Codes.diagonalRow
  rw [rosterValid,rowBlock]
  exact payloadValid K G _ _ x

theorem rowSupport (d : Nat) (w : RowLabel K G d) (a : Nat) :
    at2 (Codes.diagonalRow d).support a (rowEncode K G d w)=1↔
      ∃ x∈(rowD d).support.support (A1 K G) w,x.val=a := by
  rcases w with ⟨i,x⟩
  unfold rowEncode Codes.diagonalRow
  rw [rosterSupport,rowBlock]
  exact payloadSupport K G _ _ x a

theorem rowBefore (d : Nat) (w v : RowLabel K G d) :
    at3 ((Codes.diagonalRow d).before (rbase K)) 0 (rowEncode K G d w) (rowEncode K G d v)=1↔
    ((rowF d).obj (A1 K G)).lt w v := by
  rcases w with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  let Q : ULift.{0,0} (Fin (d+1))→Nat→Nat→Prop := fun i a b=>at3 ((block i.down.val (d-i.down.val)).before (rbase K)) 0 a b=1
  let en : (i : ULift.{0,0} (Fin (d+1)))→Payload K G i.down.val (d-i.down.val)→Nat := fun i=>payloadEncode K G i.down.val (d-i.down.val)
  have h := rosterBefore (rbase K) (fun g=>Codes.prefixed (Codes.history (min g d) (d-min g d)) Codes.empty) 0 d i.down j.down (en i x) (en j y)
  rw [rowBlock d i.down] at h
  have h1 : (i.down=j.down)↔i=j := ⟨ULift.ext,fun h=>congrArg ULift.down h⟩
  have h2 : (i.down.val<j.down.val∨i.down=j.down∧Q i (en i x) (en j y))↔
      (i.down.val<j.down.val∨i=j∧Q i (en i x) (en j y)) := or_congr Iff.rfl (and_congr h1 Iff.rfl)
  have h3 := @sigmaCodeLex (ULift.{0,0} (Fin (d+1))) (fun i=>Payload K G i.down.val (d-i.down.val))
    (fun i j=>i.down.val<j.down.val) (fun i=>((payloadF i.down.val (d-i.down.val)).obj (A1 K G)).lt)
    en Q (fun i=>payloadBefore K G i.down.val (d-i.down.val)) i j x y
  exact h.trans (h2.trans h3)

theorem rowSurj (d c : Nat) (hv : at2 ((Codes.diagonalRow d).valid (rbase K)) 0 c=1)
    (hs : ∀ a,at2 (Codes.diagonalRow d).support a c=1→admitted K a) :
    ∃ w : RowLabel K G d,rowEncode K G d w=c := by
  obtain ⟨i,p,he,hp⟩:=rosterSurj (rbase K) (fun g=>Codes.prefixed (Codes.history (min g d) (d-min g d)) Codes.empty) 0 d c hv
  rw [rowBlock] at hp
  obtain ⟨x,hx⟩:=payloadSurj K G i.val (d-i.val) p hp (fun a ha=>hs a (by
    rw [←he]
    unfold Codes.diagonalRow
    rw [rosterSupport,rowBlock]
    exact ha))
  exact ⟨⟨⟨i⟩,x⟩,by change blockCode d i (payloadEncode K G i.val (d-i.val) x)=c;rw [hx,he]⟩

#print axioms rowBefore
#print axioms rowSurj
#print axioms rowSupport
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

