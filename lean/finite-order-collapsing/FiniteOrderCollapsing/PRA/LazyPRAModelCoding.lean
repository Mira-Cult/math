import PRALogic.ModelAutomation.PackedArithmetic
import PRALogic.ModelAutomation.RecordProgram
import FiniteOrderCollapsing.Numeric.LazyNumeric
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PRALogic.ModelAutomation
variable {M : Type} [Ops M] [Model M] {k : Nat}

theorem numPRE (n : Nat) (xs : Fin k → M) :
    Aperture.PRA.eval (numPR n) xs = lit n := by
  induction n with
  | zero => exact Equations.zero _
  | succ n ih => simp only [numPR,incE,ih,lit]

def modelCodec : RecordCodec M :=
  RecordCodec.fromPair Z consN head tail headCons tailCons

def recordProgram (k : Nat) : RecordProgram k where
  nil := .zero
  cons x w := inc (pair x w)
  field w i := field i w

theorem runLitTail (w : M) (i : Nat) :
    run (tails : PR 1) (lit i) w = RecordCodec.tailIter tail i w := by
  induction i generalizing w with
  | zero => exact runZ _ _
  | succ n ih =>
    rw [RecordCodec.tailIter,←ih]
    have h : (lit (n+1) : M)=O ⊕ₚ lit n := by
      change S (lit n : M) = S Z ⊕ₚ lit n
      rw [addSucc,addZero]
    rw [h,Aperture.PRA.Packed.runPlus]
    have hh : run (tails : PR 1) (O : M) w = tail w := by
      change run (tails : PR 1) (S Z) w = tail w
      rw [runS,runZ]
      unfold at1 tails
      rw [tailE,Equations.proj]
      rfl
    rw [hh]

theorem fieldE (i : Nat) (p : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (field i p) xs =
      (modelCodec : RecordCodec M).field (Aperture.PRA.eval p xs) i := by
  rw [field,headE,twoE,numPRE,iterE,runLitTail]
  rfl

theorem recordExact : (recordProgram k).Exact (modelCodec : RecordCodec M) where
  nilEq _ := Equations.zero _
  consEq x w v := by change Aperture.PRA.eval (inc (pair x w)) v = _;rw [incE,pairE];rfl
  fieldEq w i v := fieldE i w v

theorem packModel (p : List (PR k)) : packPR p = (recordProgram k).build p := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [packPR,RecordProgram.build,recordProgram,ih]

theorem packE (p : List (PR k)) (xs : Fin k → M) :
    Aperture.PRA.eval (packPR p) xs =
      (modelCodec : RecordCodec M).pack (p.map (fun f => Aperture.PRA.eval f xs)) := by
  rw [packModel]
  exact RecordProgram.readback recordExact p xs

theorem fieldPackE (p : List (PR k)) (xs : Fin k → M) (i : Fin p.length) :
    Aperture.PRA.eval (field i.val (packPR p)) xs = Aperture.PRA.eval (p.get i) xs := by
  rw [packModel]
  exact RecordProgram.allFields recordExact p xs i

#print axioms fieldPackE
#print axioms recordExact
end FiniteTrace.LazyNumeric

