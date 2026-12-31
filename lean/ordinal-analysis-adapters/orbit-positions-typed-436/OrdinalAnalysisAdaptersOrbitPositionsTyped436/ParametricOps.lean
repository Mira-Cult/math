import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricPR
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralNumericDefs
set_option autoImplicit false
namespace NativeLongAsk.ParametricPR
open Aperture.Bridge
namespace Ops
variable {n : Nat}
def one (f : Expr 1) (x : Expr n) : Expr n := .comp f (fun _=>x)
def two (f : Expr 2) (x y : Expr n) : Expr n := .comp f (Fin.cases x (fun _=>y))
def three (f : Expr 3) (a b c : Expr n) : Expr n := .comp f (Fin.cases a (Fin.cases b (fun _=>c)))
def four (f : Expr 4) (a b c d : Expr n) : Expr n := .comp f (Fin.cases a (Fin.cases b (Fin.cases c (fun _=>d))))
def inc (x : Expr n) := one .succ x
def pred : Expr 1 := embed Aperture.Code.pred
def first : Expr 1 := embed Aperture.Code.first
def second : Expr 1 := embed Aperture.Code.second
def add (x y : Expr n) := two (embed Aperture.Code.plus) y x
def sub (x y : Expr n) := two (embed Aperture.Code.minus) y x
def chooseZero (x y z : Expr n) : Expr n :=
  .comp (.recN (.proj (0:Fin 2)) (.proj 3)) (Fin.cases x (Fin.cases y (fun _=>z)))
def eqIf (x y u v : Expr n) := chooseZero (add (sub x y) (sub y x)) u v
def ltIf (x y u v : Expr n) := chooseZero (sub y x) v u
def pair (x y : Expr n) := add (one (embed Aperture.Code.triangle) (add x y)) y
def constant (k : Nat) : Expr n := embed (Aperture.Code.constant k)
def tableStep (f : Expr 2) : Expr 2 := inc (pair (two f (.proj 1) (.proj 0)) (.proj 0))
def tablePR (f : Expr 2) : Expr 1 := .recN .zero (tableStep f)
def table2Body (f : Expr 4) : Expr 4 := inc (pair (four f (.proj 1) (.proj 0) (.proj 2) (.proj 3)) (.proj 0))
def table2PR (f : Expr 4) : Expr 3 := .recN .zero (table2Body f)
def hd (x : Expr n) : Expr n := one first (one pred x)
def tableLookup (index q w : Expr n) : Expr n :=
  hd (two (embed (Aperture.Code.iterate Aperture.Code.tails)) (sub (one pred index) q) w)

-- Finite function congruences: these make the specialization of the
-- literal helper AST reduce to the public PR helper, not just an
-- extensionally equal alternative numerical routine.
@[simp] theorem specializeOne (f : Expr 1) (x : Expr n) (v : PR 1) (c : PR 2) :
    specialize (one f x) v c = Aperture.Code.one (specialize f v c) (specialize x v c) := rfl
@[simp] theorem specializeTwo (f : Expr 2) (x y : Expr n) (v : PR 1) (c : PR 2) :
    specialize (two f x y) v c = Aperture.Code.two (specialize f v c) (specialize x v c) (specialize y v c) := by
  change PR.comp (specialize f v c) (fun i=>specialize (Fin.cases x (fun _=>y) i) v c) =
    PR.comp (specialize f v c) (Fin.cases (specialize x v c) (fun _=>specialize y v c))
  apply congrArg (PR.comp (specialize f v c))
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun q=>Fin.elim0 q) j) i
@[simp] theorem specializeThree (f : Expr 3) (a b d : Expr n) (v : PR 1) (c : PR 2) :
    specialize (three f a b d) v c = ParameterFreeReaders.Buchholz.three
      (specialize f v c) (specialize a v c) (specialize b v c) (specialize d v c) := by
  change PR.comp (specialize f v c) (fun i=>specialize (Fin.cases a (Fin.cases b (fun _=>d)) i) v c) =
    PR.comp (specialize f v c) (Fin.cases (specialize a v c) (Fin.cases (specialize b v c) (fun _=>specialize d v c)))
  apply congrArg (PR.comp (specialize f v c))
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun q=>Fin.elim0 q) k) j) i
@[simp] theorem specializeFour (f : Expr 4) (a b d e : Expr n) (v : PR 1) (c : PR 2) :
    specialize (four f a b d e) v c = ParameterFreeReaders.Buchholz.four
      (specialize f v c) (specialize a v c) (specialize b v c) (specialize d v c) (specialize e v c) := by
  change PR.comp (specialize f v c) (fun i=>specialize (Fin.cases a (Fin.cases b (Fin.cases d (fun _=>e))) i) v c) =
    PR.comp (specialize f v c) (Fin.cases (specialize a v c) (Fin.cases (specialize b v c) (Fin.cases (specialize d v c) (fun _=>specialize e v c))))
  apply congrArg (PR.comp (specialize f v c))
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.elim0 q) l) k) j) i
@[simp] theorem specializeChoose (x y z : Expr n) (v : PR 1) (c : PR 2) :
    specialize (chooseZero x y z) v c = Aperture.Code.chooseZero
      (specialize x v c) (specialize y v c) (specialize z v c) := by
  change PR.comp (.recN (.proj (0:Fin 2)) (.proj 3)) (fun i=>specialize (Fin.cases x (Fin.cases y (fun _=>z)) i) v c) =
    PR.comp (.recN (.proj (0:Fin 2)) (.proj 3)) (Fin.cases (specialize x v c) (Fin.cases (specialize y v c) (fun _=>specialize z v c)))
  apply congrArg (PR.comp (.recN (.proj (0:Fin 2)) (.proj 3)))
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun q=>Fin.elim0 q) k) j) i

@[simp] theorem specializeInc (x : Expr n) (v : PR 1) (c : PR 2) :
    specialize (inc x) v c = Aperture.Code.inc (specialize x v c) := rfl
@[simp] theorem specializePred (v : PR 1) (c : PR 2) : specialize pred v c=Aperture.Code.pred := specializeEmbed _ _ _
@[simp] theorem specializeFirst (v : PR 1) (c : PR 2) : specialize first v c=Aperture.Code.first := specializeEmbed _ _ _
@[simp] theorem specializeSecond (v : PR 1) (c : PR 2) : specialize second v c=Aperture.Code.second := specializeEmbed _ _ _
@[simp] theorem specializeAdd (x y : Expr n) (v : PR 1) (c : PR 2) :
    specialize (add x y) v c=Aperture.Code.add (specialize x v c) (specialize y v c) := by
  simp [add,Aperture.Code.add,specializeEmbed]
@[simp] theorem specializeSub (x y : Expr n) (v : PR 1) (c : PR 2) :
    specialize (sub x y) v c=Aperture.Code.sub (specialize x v c) (specialize y v c) := by
  simp [sub,Aperture.Code.sub,specializeEmbed]
@[simp] theorem specializeEq (x y u w : Expr n) (v : PR 1) (c : PR 2) :
    specialize (eqIf x y u w) v c=Aperture.Code.eqIf (specialize x v c) (specialize y v c) (specialize u v c) (specialize w v c) := by
  simp [eqIf,Aperture.Code.eqIf]
@[simp] theorem specializeLt (x y u w : Expr n) (v : PR 1) (c : PR 2) :
    specialize (ltIf x y u w) v c=Aperture.Code.ltIf (specialize x v c) (specialize y v c) (specialize u v c) (specialize w v c) := by
  simp [ltIf,Aperture.Code.ltIf]
@[simp] theorem specializePair (x y : Expr n) (v : PR 1) (c : PR 2) :
    specialize (pair x y) v c=Aperture.Code.pair (specialize x v c) (specialize y v c) := by
  simp [pair,Aperture.Code.pair,specializeEmbed]
@[simp] theorem specializeConstant (k : Nat) (v : PR 1) (c : PR 2) :
    specialize (constant (n:=n) k) v c=Aperture.Code.constant k := specializeEmbed _ _ _
@[simp] theorem specializeTable (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (tablePR f) v c=ParameterFreeReaders.Buchholz.tablePR (specialize f v c) := by
  simp [tablePR,tableStep,ParameterFreeReaders.Buchholz.tablePR,ParameterFreeReaders.Buchholz.tableStep,specialize]
@[simp] theorem specializeTable2 (f : Expr 4) (v : PR 1) (c : PR 2) :
    specialize (table2PR f) v c=ParameterFreeReaders.Buchholz.table2PR (specialize f v c) := by
  simp [table2PR,table2Body,ParameterFreeReaders.Buchholz.table2PR,ParameterFreeReaders.Buchholz.table2Body,specialize]
@[simp] theorem specializeLookup (i q w : Expr n) (v : PR 1) (c : PR 2) :
    specialize (tableLookup i q w) v c=ParameterFreeReaders.Buchholz.tableLookup
      (specialize i v c) (specialize q v c) (specialize w v c) := by
  simp [tableLookup,hd,ParameterFreeReaders.Buchholz.tableLookup,Aperture.Code.hd,specializeEmbed]
#print axioms specializeTable2
#print axioms specializeLookup
end Ops
end NativeLongAsk.ParametricPR
