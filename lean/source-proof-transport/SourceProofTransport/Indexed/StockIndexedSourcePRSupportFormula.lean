import SourceProofTransport.Indexed.StockIndexedSourcePRBounds
import ArithmeticCalculus.Support

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockIndexedSourcePRSupportFormula
open Aperture.Code Aperture.Bridge Aperture.Batch
open Z3Source
open StockIndexedSourcePRBounds (srcTag srcField tagRun fieldRunSource matchGroup matchGroupRun packVec)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable (OnTable courseCorrect priorPR priorEval appendPR leEncodeRight)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (term form seq node nodeArgSmaller decodeNode)

theorem arg2a (a b : Nat) : cons a (cons b Fin.elim0) (0 : Fin 2)=a := rfl
theorem arg2b (a b : Nat) : cons a (cons b Fin.elim0) (1 : Fin 2)=b := rfl

def maxN {n : Nat} (a b : PR n) : PR n := ltIf a b b a

theorem maxRun {n : Nat} (a b : PR n) (g : Fin n→Nat) :
    (maxN a b).eval g=max (a.eval g) (b.eval g) := by
  rw [maxN,runLt]
  by_cases h : a.eval g < b.eval g
  · rw [ite_eq_left h,Nat.max_eq_right (Nat.le_of_lt h)]
  · rw [ite_eq_right h,Nat.max_eq_left (Nat.le_of_not_gt h)]

def termSlots {n : Nat} (t : PR n) : PR n :=
  matchGroup (srcTag t) [0] (inc .zero) (inc (inc (srcField t 0)))

theorem termExact {n : Nat} (p : PR n) (g : Fin n→Nat) (x : Tm) (eq : p.eval g=term x) :
    (termSlots p).eval g=Support.term x := by
  cases x <;> simp [termSlots,matchGroupRun,tagRun,fieldRunSource,eq,term,decodeNode,packVec,
    inspectVec,runInc,PR.eval,arg2a,arg2b,Support.term,Support.slots,SortTy.level]

def formulaStep : PR 2 :=
  let w := PR.proj 0
  let t := PR.proj 1
  let f := srcField w
  let c := fun i => priorPR w (f i) t
  let s := srcTag w
  let tx := termSlots (f 1)
  let ty := termSlots (f 2)
  matchGroup s [1] (maxN (inc (f 0)) (maxN tx ty))
    (matchGroup s [2] (maxN (inc (inc (f 0))) (maxN tx ty))
      (matchGroup s [3] (c 0)
        (matchGroup s [4,5,6] (maxN (c 0) (c 1))
          (matchGroup s [7,8] (maxN (inc (f 0)) (c 1)) .zero))))

def formulaSlots : PR 1 := appendPR formulaStep
def Own (word out : Nat) : Prop := ∀ p : Fm, form p=word → out=Support.formula p

theorem formulaLocal (w z : Nat) (old : OnTable Own w z) : Own w (test formulaStep w z) := by
  intro p e
  subst w
  cases p
  case neg p =>
    have child := old (form p) (nodeArgSmaller (tag:=3) (args:=[form p]) (by simp)) p rfl
    simp only [form] at child
    simp [test,formulaStep,matchGroupRun,tagRun,fieldRunSource,priorEval,decodeNode,packVec,inspectVec,
      PR.eval,arg2a,arg2b,form,Support.formula,child]
  case imp a b =>
    have l := old (form a) (nodeArgSmaller (tag:=4) (args:=[form a,form b]) (by simp)) a rfl
    have r := old (form b) (nodeArgSmaller (tag:=4) (args:=[form a,form b]) (by simp)) b rfl
    simp only [form] at l r
    simp [test,formulaStep,matchGroupRun,tagRun,fieldRunSource,priorEval,decodeNode,packVec,inspectVec,
      PR.eval,arg2a,arg2b,maxRun,form,Support.formula,l,r]
  case and a b =>
    have l := old (form a) (nodeArgSmaller (tag:=5) (args:=[form a,form b]) (by simp)) a rfl
    have r := old (form b) (nodeArgSmaller (tag:=5) (args:=[form a,form b]) (by simp)) b rfl
    simp only [form] at l r
    simp [test,formulaStep,matchGroupRun,tagRun,fieldRunSource,priorEval,decodeNode,packVec,inspectVec,
      PR.eval,arg2a,arg2b,maxRun,form,Support.formula,l,r]
  case or a b =>
    have l := old (form a) (nodeArgSmaller (tag:=6) (args:=[form a,form b]) (by simp)) a rfl
    have r := old (form b) (nodeArgSmaller (tag:=6) (args:=[form a,form b]) (by simp)) b rfl
    simp only [form] at l r
    simp [test,formulaStep,matchGroupRun,tagRun,fieldRunSource,priorEval,decodeNode,packVec,inspectVec,
      PR.eval,arg2a,arg2b,maxRun,form,Support.formula,l,r]
  case all s p =>
    have c := old (form p) (nodeArgSmaller (tag:=7) (args:=[s.level,form p]) (by simp)) p rfl
    simp only [form] at c
    simp [test,formulaStep,matchGroupRun,tagRun,fieldRunSource,priorEval,decodeNode,packVec,inspectVec,
      PR.eval,arg2a,arg2b,maxRun,runInc,form,Support.slots,Support.formula,c]
  case ex s p =>
    have c := old (form p) (nodeArgSmaller (tag:=8) (args:=[s.level,form p]) (by simp)) p rfl
    simp only [form] at c
    simp [test,formulaStep,matchGroupRun,tagRun,fieldRunSource,priorEval,decodeNode,packVec,inspectVec,
      PR.eval,arg2a,arg2b,maxRun,runInc,form,Support.slots,Support.formula,c]
  case eq s x y =>
    let g := cons (form (.eq s x y)) (cons z Fin.elim0)
    have r1 : (srcField (.proj 0) 1 : PR 2).eval g=term x := by
      simp [g,fieldRunSource,form,decodeNode,packVec,inspectVec,PR.eval,arg2a,arg2b]
    have r2 : (srcField (.proj 0) 2 : PR 2).eval g=term y := by
      simp [g,fieldRunSource,form,decodeNode,packVec,inspectVec,PR.eval,arg2a,arg2b]
    have exactX := termExact _ g x r1
    have exactY := termExact _ g y r2
    simp only [g,form] at exactX exactY
    change formulaStep.eval g=_
    simp [formulaStep,matchGroupRun,tagRun,fieldRunSource,decodeNode,packVec,inspectVec,maxRun,runInc,
      exactX,exactY,g,PR.eval,arg2a,arg2b,form,Support.formula,Support.slots]
  case mem s x y =>
    let g := cons (form (.mem s x y)) (cons z Fin.elim0)
    have r1 : (srcField (.proj 0) 1 : PR 2).eval g=term x := by
      simp [g,fieldRunSource,form,decodeNode,packVec,inspectVec,PR.eval,arg2a,arg2b]
    have r2 : (srcField (.proj 0) 2 : PR 2).eval g=term y := by
      simp [g,fieldRunSource,form,decodeNode,packVec,inspectVec,PR.eval,arg2a,arg2b]
    have exactX := termExact _ g x r1
    have exactY := termExact _ g y r2
    simp only [g,form] at exactX exactY
    change formulaStep.eval g=_
    simp [formulaStep,matchGroupRun,tagRun,fieldRunSource,decodeNode,packVec,inspectVec,maxRun,runInc,
      exactX,exactY,g,PR.eval,arg2a,arg2b,form,Support.formula,Support.slots,SortTy.level]
  all_goals simp [test,formulaStep,matchGroupRun,tagRun,decodeNode,form,PR.eval,arg2a,arg2b,Support.formula]

theorem formulaExact (a : Fm) :
    Aperture.Code.unary formulaSlots (form a)=Support.formula a :=
  courseCorrect formulaStep Own formulaLocal _ a rfl

def sideStep : PR 2 :=
  let w := PR.proj 0
  let l := one second (one pred w)
  let a := one first (one pred w)
  chooseZero w .zero (maxN (one formulaSlots a) (priorPR w l (.proj 1)))

def sideList : PR 1 := appendPR sideStep
def SideOwn (w out : Nat) : Prop := ∀ xs : List Fm, vec (xs.map form)=w → out=Support.formulas xs

theorem sideLocal (w t : Nat) (older : OnTable SideOwn w t) : SideOwn w (test sideStep w t) := by
  intro xs e
  subst w
  cases xs with
  | nil => rfl
  | cons a xs =>
    have previous := older _ (Nat.lt_succ_of_le (leEncodeRight (form a) (vec (xs.map form)))) xs rfl
    simp only [List.map_cons,vec,Nat.add_sub_add_right] at previous
    simp [test,sideStep,runChoose,runOne,runFirst,runSecond,runPred,maxRun,priorEval,PR.eval,arg2a,arg2b,
      vec,decoded,formulaExact,Support.formulas,previous]

theorem sideListExact (xs : List Fm) :
    Aperture.Code.unary sideList (vec (xs.map form))=Support.formulas xs :=
  courseCorrect sideStep SideOwn sideLocal _ xs rfl

def seqSlots {n : Nat} (q : PR n) : PR n :=
  maxN (one sideList (field q 0)) (one sideList (field q 1))

theorem seqExact {n : Nat} (p : PR n) (g : Fin n→Nat) (q : Seq) (eq : p.eval g=seq q) :
    (seqSlots p).eval g=Support.side q := by
  simp [seqSlots,maxRun,runOne,fieldRun,eq,seq,packVec,inspectVec,sideListExact,Support.side]

#print axioms formulaExact
#print axioms seqExact
end StockIndexedSourcePRSupportFormula
