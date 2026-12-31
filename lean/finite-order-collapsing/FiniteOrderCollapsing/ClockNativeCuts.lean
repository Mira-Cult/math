import OrdinalAnalysis.IndexedReindex
import FiniteOrderCollapsing.ClockNativeOperators
set_option autoImplicit false
open scoped Classical
namespace FiniteTrace.ClockNative
open OrdinalAnalysis
open Capability.Operator
universe u

def finiteIndex (n m : Nat) (h : n≤m) :
    RelationalEmbedding (RelationalOrder.finite (n+1):RelationalOrder.{u}) (RelationalOrder.finite (m+1)) where
  embed x:=⟨⟨x.down.val,by have :=x.down.isLt;omega⟩⟩
  injective x y eq:=ULift.ext (Fin.ext (congrArg (fun z : ULift (Fin (m+1))=>z.down.val) eq))
  exact _ _:=Iff.rfl

theorem finiteIndexInitial (n m : Nat) (h : n≤m) :
    (finiteIndex.{u} n m h).InitialImage := by
  intro x y hy
  have h' : y.down.val<n+1:=by
    change y.down.val<x.down.val at hy
    have :=x.down.isLt
    omega
  exact ⟨⟨⟨y.down.val,h'⟩⟩,ULift.ext (Fin.ext rfl)⟩

def naturalIndex (n : Nat) :
    RelationalEmbedding (RelationalOrder.finite (n+1):RelationalOrder.{u}) RelationalOrder.natural where
  embed x:=⟨x.down.val⟩
  injective _ _ e:=ULift.ext (Fin.ext (congrArg ULift.down e))
  exact _ _:=Iff.rfl

theorem naturalIndexInitial (n : Nat) : (naturalIndex.{u} n).InitialImage := by
  intro x y hy
  have h : y.down<n+1:=by
    change y.down<x.down.val at hy
    have :=x.down.isLt
    omega
  exact ⟨⟨⟨y.down,h⟩⟩,ULift.ext rfl⟩

def fixedToFixed (g n m : Nat) (h : n≤m) : FunctorEmbedding (fixedCutoff g n) (fixedCutoff g m) :=
  FunctorEmbedding.prepend (FunctorEmbedding.reindex (finiteIndex n m h) (fun _=>FunctorEmbedding.id _))

def fixedToGrade (g n : Nat) : FunctorEmbedding (fixedCutoff g n) (clockOperator g) :=
  FunctorEmbedding.prepend (FunctorEmbedding.reindex (naturalIndex n) (fun _=>FunctorEmbedding.id _))

theorem fixedToFixedInitial (g n m : Nat) (h : n≤m) (A : RelationalOrder.{0}) :
    ((fixedToFixed g n m h).component A).InitialImage := by
  apply FunctorEmbedding.prependInitial
  exact RelationalOrder.reindexIdInitial (finiteIndex n m h)
    (fun i=>((clockHistoryFunctor g i.down.val).binarySum (OrderFunctor.constant RelationalOrder.singleton)).obj A)
    (finiteIndexInitial n m h)

theorem fixedToGradeInitial (g n : Nat) (A : RelationalOrder.{0}) :
    ((fixedToGrade g n).component A).InitialImage := by
  apply FunctorEmbedding.prependInitial
  exact RelationalOrder.reindexIdInitial (naturalIndex n)
    (fun i=>((clockHistoryFunctor g i.down).binarySum (OrderFunctor.constant RelationalOrder.singleton)).obj A)
    (naturalIndexInitial n)

theorem fixedCoherent (g n m : Nat) (h : n≤m) (A : RelationalOrder.{0}) (x : ((fixedCutoff g n).obj A).Carrier) :
    ((fixedToGrade g m).component A).embed (((fixedToFixed g n m h).component A).embed x)=
      ((fixedToGrade g n).component A).embed x := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b <;> rfl

def diagonalToMaster (n : Nat) :
    RelationalEmbedding (diagonalCutoff n) diagonalIndex :=
  RelationalOrder.reindexMap (naturalIndex n) (fun i=>RelationalEmbedding.id (RelationalOrder.finite (i.down.val+1)))

def diagonalToDiagonal (n m : Nat) (h : n≤m) :
    RelationalEmbedding (diagonalCutoff n) (diagonalCutoff m) :=
  RelationalOrder.reindexMap (finiteIndex n m h) (fun i=>RelationalEmbedding.id (RelationalOrder.finite (i.down.val+1)))

theorem diagonalToMasterInitial (n : Nat) : (diagonalToMaster n).InitialImage :=
  RelationalOrder.reindexIdInitial (naturalIndex n) (fun i=>RelationalOrder.finite (i.down+1))
    (naturalIndexInitial n)

theorem diagonalToDiagonalInitial (n m : Nat) (h : n≤m) : (diagonalToDiagonal n m h).InitialImage :=
  RelationalOrder.reindexIdInitial (finiteIndex n m h) (fun i=>RelationalOrder.finite (i.down.val+1))
    (finiteIndexInitial n m h)

def masterToMaster (n m : Nat) (h : n≤m) : FunctorEmbedding (masterCutoff n) (masterCutoff m) :=
  FunctorEmbedding.prepend (FunctorEmbedding.reindex (diagonalToDiagonal n m h) (fun _=>FunctorEmbedding.id _))

def masterToFull (n : Nat) : FunctorEmbedding (masterCutoff n) clockMaster :=
  FunctorEmbedding.prepend (FunctorEmbedding.reindex (diagonalToMaster n) (fun _=>FunctorEmbedding.id _))

theorem masterToMasterInitial (n m : Nat) (h : n≤m) (A : RelationalOrder.{0}) :
    ((masterToMaster n m h).component A).InitialImage := by
  apply FunctorEmbedding.prependInitial
  exact RelationalOrder.reindexIdInitial (diagonalToDiagonal n m h)
    (fun i=>((clockHistoryFunctor i.2.down.val (i.1.down.val-i.2.down.val)).binarySum
      (OrderFunctor.constant RelationalOrder.singleton)).obj A)
    (diagonalToDiagonalInitial n m h)

theorem masterToFullInitial (n : Nat) (A : RelationalOrder.{0}) :
    ((masterToFull n).component A).InitialImage := by
  apply FunctorEmbedding.prependInitial
  exact RelationalOrder.reindexIdInitial (diagonalToMaster n)
    (fun i=>((clockHistoryFunctor i.2.down.val (i.1.down-i.2.down.val)).binarySum
      (OrderFunctor.constant RelationalOrder.singleton)).obj A)
    (diagonalToMasterInitial n)

theorem masterCoherent (n m : Nat) (h : n≤m) (A : RelationalOrder.{0}) (x : ((masterCutoff n).obj A).Carrier) :
    ((masterToFull m).component A).embed (((masterToMaster n m h).component A).embed x)=
      ((masterToFull n).component A).embed x := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b <;> rfl

theorem gradeExhaust (g : Nat) (A : RelationalOrder.{0}) (x : ((clockOperator g).obj A).Carrier) :
    ∃ n,∃ y,((fixedToGrade g n).component A).embed y=x := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b with
  | false => exact ⟨0,⟨⟨false⟩,x⟩,rfl⟩
  | true =>
    rcases x with ⟨d,x⟩
    exact ⟨d.down,⟨⟨true⟩,⟨⟨⟨d.down,by omega⟩⟩,x⟩⟩,rfl⟩

theorem masterExhaust (A : RelationalOrder.{0}) (x : (clockMaster.obj A).Carrier) :
    ∃ n,∃ y,((masterToFull n).component A).embed y=x := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b with
  | false => exact ⟨0,⟨⟨false⟩,x⟩,rfl⟩
  | true =>
    rcases x with ⟨⟨d,i⟩,x⟩
    exact ⟨d.down,⟨⟨true⟩,⟨⟨⟨⟨d.down,by omega⟩⟩,i⟩,x⟩⟩,rfl⟩

theorem fixedToGradeSupport (g n : Nat) (A : RelationalOrder.{0}) (x : ((fixedCutoff g n).obj A).Carrier) :
    (clockOperatorDilator g).support.support A (((fixedToGrade g n).component A).embed x)=
      (fixedCutoffDilator g n).support.support A x := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b <;> rfl

theorem masterToFullSupport (n : Nat) (A : RelationalOrder.{0}) (x : ((masterCutoff n).obj A).Carrier) :
    clockMasterDilator.support.support A (((masterToFull n).component A).embed x)=
      (masterCutoffDilator n).support.support A x := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b <;> rfl

#print axioms fixedToFixedInitial
#print axioms fixedToGradeInitial
#print axioms fixedCoherent
#print axioms masterToFullInitial
#print axioms masterToMasterInitial
#print axioms masterCoherent
#print axioms gradeExhaust
#print axioms masterExhaust
#print axioms masterToFullSupport
end FiniteTrace.ClockNative

