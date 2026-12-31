import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatClockNumeric
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRecode
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before
variable (K : Codes) (G : Grammar K)

abbrev FullRow (d : Nat) := RowLabel K G d

def flatRowEncode (d : Nat) (w : FullRow K G d) : Nat :=
  encode w.1.down.val (payloadEncode K G w.1.down.val (d-w.1.down.val) w.2)

theorem flatRowBefore (d : Nat) (w v : FullRow K G d) :
    at3 (indexBefore (Codes.flatPayload.before (rbase K))) 0 (flatRowEncode K G d w) (flatRowEncode K G d v)=1↔
    ((rowF d).obj (A1 K G)).lt w v := by
  rcases w with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  let Q : ULift.{0,0} (Fin (d+1))→Nat→Nat→Prop := fun _ a b=>at3 (Codes.flatPayload.before (rbase K)) 0 a b=1
  let en : (i : ULift.{0,0} (Fin (d+1)))→Payload K G i.down.val (d-i.down.val)→Nat := fun i=>payloadEncode K G i.down.val (d-i.down.val)
  have h := indexBeforeIff (Codes.flatPayload.before (rbase K)) 0 i.down.val j.down.val (en i x) (en j y)
  have h1 : (i.down.val=j.down.val)↔i=j := ⟨fun e=>ULift.ext (Fin.ext e),fun e=>congrArg (fun k=>k.down.val) e⟩
  have h2 : (i.down.val<j.down.val∨i.down.val=j.down.val∧Q i (en i x) (en j y))↔
      (i.down.val<j.down.val∨i=j∧Q i (en i x) (en j y)) := or_congr Iff.rfl (and_congr h1 Iff.rfl)
  have h3 := @sigmaCodeLex (ULift.{0,0} (Fin (d+1))) (fun i=>Payload K G i.down.val (d-i.down.val))
    (fun i j=>i.down.val<j.down.val) (fun i=>((payloadF i.down.val (d-i.down.val)).obj (A1 K G)).lt)
    en Q (fun i=>payloadBefore K G i.down.val (d-i.down.val)) i j x y
  exact h.trans (h2.trans h3)

def fullOuterF : OrderFunctor.{0} := OrderFunctor.indexedSum RelationalOrder.natural (fun d=>rowF d.down)
abbrev FullOuter := (fullOuterF.obj (A1 K G)).Carrier

def fullOuterEncode (w : FullOuter K G) : Nat :=
  encode w.1.down (flatRowEncode K G w.1.down w.2)

theorem fullOuterBefore (w v : FullOuter K G) :
    at3 (Codes.flatMasterBlocks.before (rbase K)) 0 (fullOuterEncode K G w) (fullOuterEncode K G v)=1↔
    (fullOuterF.obj (A1 K G)).lt w v := by
  rcases w with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  let Q : ULift.{0,0} Nat→Nat→Nat→Prop := fun _ a b=>at3 (indexBefore (Codes.flatPayload.before (rbase K))) 0 a b=1
  let en : (i : ULift.{0,0} Nat)→FullRow K G i.down→Nat := fun i=>flatRowEncode K G i.down
  have h := indexBeforeIff (indexBefore (Codes.flatPayload.before (rbase K))) 0 i.down j.down (en i x) (en j y)
  have h1 : (i.down=j.down)↔i=j := ⟨ULift.ext,fun h=>congrArg ULift.down h⟩
  have h2 : (i.down<j.down∨i.down=j.down∧Q i (en i x) (en j y))↔
      (i.down<j.down∨i=j∧Q i (en i x) (en j y)) := or_congr Iff.rfl (and_congr h1 Iff.rfl)
  have h3 := @sigmaCodeLex (ULift.{0,0} Nat) (fun i=>FullRow K G i.down)
    (fun i j=>i.down<j.down) (fun i=>((rowF i.down).obj (A1 K G)).lt)
    en Q (fun i=>flatRowBefore K G i.down) i j x y
  exact h.trans (h2.trans h3)

abbrev FullMasterBlock := (RelationalOrder.indexedSum diagonalIndex
    (fun i=>((payloadF i.2.down.val (i.1.down-i.2.down.val)).obj (A1 K G)))).Carrier

def flattenFullMaster (w : FullMasterBlock K G) : FullOuter K G := ⟨w.1.1,⟨w.1.2,w.2⟩⟩

theorem fullMasterOrder (w v : FullMasterBlock K G) :
    (fullOuterF.obj (A1 K G)).lt (flattenFullMaster K G w) (flattenFullMaster K G v)↔
    (RelationalOrder.indexedSum diagonalIndex (fun i=>((payloadF i.2.down.val (i.1.down-i.2.down.val)).obj (A1 K G)))).lt w v :=
  (sigmaAssocLex RelationalOrder.natural.lt (fun i=>(RelationalOrder.finite (i.down+1)).lt)
    (fun i=>((payloadF i.2.down.val (i.1.down-i.2.down.val)).obj (A1 K G)).lt) w v).symm


end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
