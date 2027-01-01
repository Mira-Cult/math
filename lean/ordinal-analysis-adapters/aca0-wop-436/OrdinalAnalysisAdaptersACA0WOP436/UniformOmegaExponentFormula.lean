import L2Logic.ArithmeticRelations
import L2Logic.CodedWellOrder
import ParameterFreeReadersCoding.PackedWordAlgebra

set_option autoImplicit false
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.Arithmetized
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA
open ParameterFreeReaders.PackedWords
def eqR {n : Nat} (x y : PR n) : Relation n := .check (eqIf x y (constant 1) .zero)
def ltR {n : Nat} (x y : PR n) : Relation n := .check (ltIf x y (constant 1) .zero)
def orR {n : Nat} (p q : Relation n) : Relation n := .imp (.neg p) q
def inD {n : Nat} (x : PR n) : Relation n := .mem 1 x
def lessX {n : Nat} (x y : PR n) : Relation n := .mem 2 (pair x y)
def leX {n : Nat} (x y : PR n) : Relation n := orR (eqR x y) (lessX x y)
def len {n : Nat} (w : PR n) : PR n := one lengthPR w
def elem {n : Nat} (i w : PR n) : PR n := hd (two (iterate tails) i w)
def validWord : Relation 1 :=
  Relation.and
    (.all (.imp (ltR (.proj 0) (len (.proj 1))) (inD (elem (.proj 0) (.proj 1)))))
    (.all (.all (.imp (Relation.and (ltR (.proj 1) (.proj 0)) (ltR (.proj 0) (len (.proj 2))))
      (leX (elem (.proj 0) (.proj 2)) (elem (.proj 1) (.proj 2))))))
def properPrefix : Relation 2 :=
  Relation.and (ltR (len (.proj 0)) (len (.proj 1)))
    (.all (.imp (ltR (.proj 0) (len (.proj 1)))
      (eqR (elem (.proj 0) (.proj 1)) (elem (.proj 0) (.proj 2)))))
def firstDifference : Relation 2 :=
  Relation.ex (Relation.and (ltR (.proj 0) (len (.proj 1)))
    (Relation.and (ltR (.proj 0) (len (.proj 2)))
      (Relation.and (lessX (elem (.proj 0) (.proj 1)) (elem (.proj 0) (.proj 2)))
        (.all (.imp (ltR (.proj 0) (.proj 1))
          (eqR (elem (.proj 0) (.proj 2)) (elem (.proj 0) (.proj 3))))))))
def wordLess : Relation 2 := orR properPrefix firstDifference
def linearOrder : Relation 0 :=
  Relation.and
    (.all (.imp (inD (.proj 0)) (.neg (lessX (.proj 0) (.proj 0)))))
    (Relation.and
      (.all (.all (.all (.imp (inD (.proj 2)) (.imp (inD (.proj 1)) (.imp (inD (.proj 0))
        (.imp (lessX (.proj 2) (.proj 1)) (.imp (lessX (.proj 1) (.proj 0))
          (lessX (.proj 2) (.proj 0))))))))))
      (.all (.all (.imp (inD (.proj 1)) (.imp (inD (.proj 0))
        (orR (eqR (.proj 1) (.proj 0)) (orR (lessX (.proj 1) (.proj 0)) (lessX (.proj 0) (.proj 1)))))))))
def inDom : L2.Form := (inD (.proj 0) : Relation 1).compile (fun _ => .var 1)
def inLess : L2.Form := (lessX (.proj 0) (.proj 1) : Relation 2).compile (Fin.cases (.var 2) (fun _ => .var 1))
def powDom : L2.Form := validWord.compile (fun _ => .var 1)
def powLess : L2.Form := wordLess.compile (Fin.cases (.var 2) (fun _ => .var 1))
def linearF : L2.Form := linearOrder.compile Fin.elim0
def preservationFormula : L2.Form :=
  .all1 1 (.all1 2 (.imp linearF (.imp (CodedOmega.wellOrderFormula inDom inLess)
    (CodedOmega.wellOrderFormula powDom powLess))))
theorem componentArithmetic : IsArith inDom ∧ IsArith inLess ∧ IsArith powDom ∧ IsArith powLess ∧ IsArith linearF :=
  ⟨Relation.compile_arith _ _,Relation.compile_arith _ _,Relation.compile_arith _ _,Relation.compile_arith _ _,Relation.compile_arith _ _⟩
#print axioms componentArithmetic
end L2Logic.OmegaExponent
