import ArithmeticCodingMathlib.LiteralPRSound
import ArithmeticCoding.ReceiptGuard
import ArithmeticCoding.PairingOrder
import Mathlib.Computability.PartrecCode
set_option autoImplicit false
namespace Aperture.ComputabilityBridge.RecursiveReceipt
open Aperture.Bridge Aperture.Code
open Aperture.Batch (encode decode decoded encode_leLeft encode_leRight)
open Nat.Partrec Denumerable
abbrev Machine := Nat.Partrec.Code

def timesPR : PR 2 := .recN .zero (add (.proj 0) (.proj 2))
theorem timesPRExact (a b : Nat) : test timesPR a b=a*b := by
  induction a with
  | zero=>change 0=0*b; simp
  | succ a ih =>
    change (add (.proj 0) (.proj 2) : PR 3).eval
      (cons (test timesPR a b) (cons a (cons b Fin.elim0)))=_
    rw [runAdd]
    change test timesPR a b+b=(a+1)*b
    rw [ih,Nat.add_mul]
    simp

def mulE {n : Nat} (a b : PR n) := two timesPR a b
theorem mulEExact {n : Nat} (a b : PR n) (xs : Fin n→Nat) :
    (mulE a b).eval xs=a.eval xs*b.eval xs := by rw [mulE,runTwo,timesPRExact]

/-- Mathlib's square pairing, literally compiled in the independent
primitive-recursive syntax. The receipt tree itself uses the existing
arithmetic-coding Cantor pair, so the two encodings are not confused. -/
def squarePairE {n : Nat} (a b : PR n) : PR n :=
  ltIf a b (add (mulE b b) a) (add (add (mulE a a) a) b)
theorem squarePairEExact {n : Nat} (a b : PR n) (xs : Fin n→Nat) :
    (squarePairE a b).eval xs=Nat.pair (a.eval xs) (b.eval xs) := by
  rw [squarePairE,runLt,runAdd,runAdd,runAdd,mulEExact,mulEExact]
  rfl

abbrev E := PR 1
abbrev G := ReceiptGuard
def root : E := .proj 0
def num (n : Nat) : E := constant n
def fstE (a : E) := one first a
def sndE (a : E) := one second a
def predE (a : E) := one pred a
def fieldE : Nat → E → E
  | 0,r=>fstE r
  | j+1,r=>fieldE j (sndE r)
def field (j : Nat) (r : E) := fieldE j (predE r)

def rowTuple : List Nat→Nat
  | []=>0
  | a::xs=>encode a (rowTuple xs)

def receipt (c n v f g a m x y : Nat) : Nat :=
  rowTuple [c,n,v,f,g,a,m,x,y]+1

def fieldH (j r : Nat) : Nat := unary (field j root) r
theorem unaryOneE (f x : E) (n : Nat) : unary (one f x) n=unary f (unary x n) := by
  unfold unary
  rw [runOne]
  rfl
@[simp] theorem unaryRoot (n : Nat) : unary root n=n := rfl
@[simp] theorem unaryFstE (r : E) (n : Nat) : unary (fstE r) n=(decode (unary r n)).1 := by
  rw [fstE,unaryOneE,runFirst]
@[simp] theorem unarySndE (r : E) (n : Nat) : unary (sndE r) n=(decode (unary r n)).2 := by
  rw [sndE,unaryOneE,runSecond]
@[simp] theorem unaryPredE (r : E) (n : Nat) : unary (predE r) n=unary r n-1 := by
  rw [predE,unaryOneE,runPred]

theorem unaryFieldE (j : Nat) (r : E) (n : Nat) :
    unary (fieldE j r) n=unary (fieldE j root) (unary r n) := by
  induction j generalizing r n with
  | zero=>simp [fieldE]
  | succ j ih=>
    simp only [fieldE]
    calc
      _ = unary (fieldE j root) (unary (sndE r) n) := ih _ _
      _ = unary (fieldE j root) (unary (sndE root) (unary r n)) := by simp
      _ = _ := (ih _ _).symm

theorem fieldETuple (xs : List Nat) (j : Nat) :
    unary (fieldE j root) (rowTuple xs)=(xs[j]?).getD 0 := by
  induction j generalizing xs with
  | zero=>cases xs <;> simp [fieldE,rowTuple,decoded,decode]
  | succ j ih =>
    rw [fieldE,unaryFieldE]
    cases xs with
    | nil=>simpa [rowTuple,decode] using ih []
    | cons a xs => 
      simp only [unarySndE,unaryRoot,rowTuple,decoded]
      exact ih xs

theorem fieldReceipt (c n v f g a m x y j : Nat) :
    fieldH j (receipt c n v f g a m x y)=([c,n,v,f,g,a,m,x,y][j]?).getD 0 := by
  unfold fieldH field receipt
  rw [unaryFieldE]
  simp only [unaryPredE,unaryRoot,Nat.add_sub_cancel]
  exact fieldETuple _ _

theorem fieldCompose (j : Nat) (r : E) (n : Nat) :
    unary (field j r) n=fieldH j (unary r n) := by
  unfold field fieldH
  calc
    _ = unary (fieldE j root) (unary (predE r) n) := unaryFieldE _ _ _
    _ = unary (fieldE j root) (unary (predE root) (unary r n)) := by simp
    _ = _ := (unaryFieldE _ _ _).symm

theorem rowTupleLe (xs : List Nat) (n : Nat) (h : n∈xs) : n≤rowTuple xs := by
  induction xs with
  | nil=>simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact encode_leLeft _ _
    · exact (ih h).trans (encode_leRight a (rowTuple xs))
theorem childLess (c n v f g a m x y : Nat) :
    x<receipt c n v f g a m x y ∧ y<receipt c n v f g a m x y := by
  constructor <;> apply Nat.lt_succ_of_le <;> apply rowTupleLe <;> simp

def all : List G→G
  | []=>.yes
  | g::gs=>.both g (all gs)
def any : List G→G
  | []=>.no
  | g::gs=>.either g (any gs)

def eq (a b : E) : G := .equal a b
def is (a : E) (b : Nat) : G := eq a (num b)
def pos (a : E) : G := .less (num 0) a
def cOf := field 0
def nOf := field 1
def vOf := field 2
def fOf := field 3
def gOf := field 4
def aOf := field 5
def mOf := field 6
def xOf := field 7
def yOf := field 8

def child (r c n : E) : G := all [.prior r,eq (cOf r) c,eq (nOf r) n]
def pairCode (a b : E) : E := add (mulE (num 4) (squarePairE a b)) (num 4)
def compCode (a b : E) : E := add (mulE (num 4) (squarePairE a b)) (num 6)
def precCode (a b : E) : E := add (mulE (num 4) (squarePairE a b)) (num 5)
def findCode (a : E) : E := add (mulE (num 4) a) (num 7)

/-- Actual rules for independent partial recursive code derivations.
Each child is strictly smaller by the generic prior-receipt guard.
The auxiliary a,m fields certify the square-pair decomposition; the
value v is the actual result. -/
def evalGuard : G :=
  let c:=cOf root
  let n:=nOf root
  let v:=vOf root
  let f:=fOf root
  let g:=gOf root
  let a:=aOf root
  let m:=mOf root
  let x:=xOf root
  let y:=yOf root
  let unpair := eq (squarePairE a m) n
  all [pos root,any [
    all [is c 0,is v 0],
    all [is c 1,eq v (inc n)],
    all [is c 2,unpair,eq v a],
    all [is c 3,unpair,eq v m],
    all [eq c (pairCode f g),child x f n,child y g n,eq v (squarePairE (vOf x) (vOf y))],
    all [eq c (compCode f g),child x g n,child y f (vOf x),eq v (vOf y)],
    all [eq c (precCode f g),unpair,any [
      all [is m 0,child x f a,eq v (vOf x)],
      all [pos m,child x c (squarePairE a (predE m)),
        child y g (squarePairE a (squarePairE (predE m) (vOf x))),eq v (vOf y)]
    ]],
    all [eq c (findCode f),unpair,child x f n,any [
      all [is (vOf x) 0,eq v m],
      all [pos (vOf x),child y c (squarePairE a (inc m)),eq v (vOf y)]
    ]]
  ]]

def evalValidPR : PR 1 := evalGuard.accepts

@[simp] theorem unaryNum (k n : Nat) : unary (num k) n=k := runConstant _ _
@[simp] theorem unaryInc (p : E) (n : Nat) : unary (inc p) n=unary p n+1 := runInc _ _
@[simp] theorem unaryAdd (p q : E) (n : Nat) : unary (add p q) n=unary p n+unary q n := runAdd _ _ _
@[simp] theorem unaryMul (p q : E) (n : Nat) : unary (mulE p q) n=unary p n*unary q n := mulEExact _ _ _
@[simp] theorem unarySquarePair (p q : E) (n : Nat) :
    unary (squarePairE p q) n=Nat.pair (unary p n) (unary q n) := squarePairEExact _ _ _

def codeH := fieldH 0
def inputH := fieldH 1
def valueH := fieldH 2
def fnH := fieldH 3
def gnH := fieldH 4
def aaH := fieldH 5
def mmH := fieldH 6
def child₀H := fieldH 7
def child₁H := fieldH 8

def ChildH (r x c n : Nat) : Prop :=
  x<r ∧ unary evalValidPR x=1 ∧ codeH x=c ∧ inputH x=n

def LocalRule (r : Nat) : Prop :=
  let c:=codeH r
  let n:=inputH r
  let v:=valueH r
  let f:=fnH r
  let g:=gnH r
  let a:=aaH r
  let m:=mmH r
  let x:=child₀H r
  let y:=child₁H r
  let u := Nat.pair a m=n
  0<r ∧ (
    (c=0 ∧ v=0) ∨
    (c=1 ∧ v=n+1) ∨
    (c=2 ∧ u ∧ v=a) ∨
    (c=3 ∧ u ∧ v=m) ∨
    (c=4*Nat.pair f g+4 ∧ ChildH r x f n ∧ ChildH r y g n ∧ v=Nat.pair (valueH x) (valueH y)) ∨
    (c=4*Nat.pair f g+6 ∧ ChildH r x g n ∧ ChildH r y f (valueH x) ∧ v=valueH y) ∨
    (c=4*Nat.pair f g+5 ∧ u ∧ (
      (m=0 ∧ ChildH r x f a ∧ v=valueH x) ∨
      (0<m ∧ ChildH r x c (Nat.pair a (m-1)) ∧
        ChildH r y g (Nat.pair a (Nat.pair (m-1) (valueH x))) ∧ v=valueH y))) ∨
    (c=4*f+7 ∧ u ∧ ChildH r x f n ∧ (
      (valueH x=0 ∧ v=m) ∨
      (0<valueH x ∧ ChildH r y c (Nat.pair a (m+1)) ∧ v=valueH y))))

theorem evalGuardExact (r : Nat) : unary evalValidPR r=1 ↔ LocalRule r := by
  rw [evalValidPR,ReceiptGuard.acceptsLocal]
  change evalGuard.sat (fun k=>unary evalValidPR k=1) r ↔ _
  simp [evalGuard,LocalRule,all,any,eq,is,pos,child,ReceiptGuard.sat,cOf,nOf,vOf,fOf,gOf,aOf,mOf,xOf,yOf,
    pairCode,compCode,precCode,findCode,ChildH,codeH,inputH,valueH,fnH,gnH,aaH,mmH,child₀H,child₁H,fieldCompose,and_assoc]

theorem fieldReceiptCodes (c n v f g a m x y : Nat) :
    codeH (receipt c n v f g a m x y)=c ∧ inputH (receipt c n v f g a m x y)=n ∧
    valueH (receipt c n v f g a m x y)=v ∧ fnH (receipt c n v f g a m x y)=f ∧
    gnH (receipt c n v f g a m x y)=g ∧ aaH (receipt c n v f g a m x y)=a ∧
    mmH (receipt c n v f g a m x y)=m ∧ child₀H (receipt c n v f g a m x y)=x ∧ child₁H (receipt c n v f g a m x y)=y := by
  simp [codeH,inputH,valueH,fnH,gnH,aaH,mmH,child₀H,child₁H,fieldReceipt]

#print axioms evalGuardExact
#print axioms squarePairEExact
#print axioms fieldReceipt
#print axioms fieldCompose
end Aperture.ComputabilityBridge.RecursiveReceipt
