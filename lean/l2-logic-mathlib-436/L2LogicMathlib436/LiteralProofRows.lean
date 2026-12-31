import L2LogicMathlib436.LiteralSyntaxSubstitution
import L2LogicMathlib436.ProofNumeric

/-! Explicit PR output encodings for the original proof certificate checker. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal
open Aperture.Bridge Aperture.Code Aperture.KB ArithmeticCodingMathlib
open L2Logic.ACA0

def infoCode : RawInfo → Nat
  | none => 0
  | some (h,p) => L2Logic.CodedOmega.pair h p+1

def listArgPR {n : Nat} (i : Nat) (a : PR n) : PR n :=
  match i with
  | 0 => hd a
  | j+1 => listArgPR j (tl a)

def arityPR {n : Nat} (i : Nat) (a : PR n) : PR n :=
  match i with
  | 0 => chooseZero a (constant 1) .zero
  | j+1 => chooseZero a .zero (arityPR j (tl a))

theorem listArgPRExact {n : Nat} (i : Nat) (a : PR n) (xs) :
    (listArgPR i a).eval xs=arg i (unpack (a.eval xs)) := by
  induction i generalizing a with
  | zero =>
    rw [listArgPR,runHd]
    cases h:a.eval xs <;> simp [arg,unpack,show Aperture.Batch.decode 0 = (0,0) from rfl]
  | succ j ih =>
    rw [listArgPR,ih,runTl]
    cases h:a.eval xs <;> simp [arg,unpack,show Aperture.Batch.decode 0 = (0,0) from rfl]

theorem arityPRExact {n : Nat} (i : Nat) (a : PR n) (xs) :
    (arityPR i a).eval xs=bit (decide ((unpack (a.eval xs)).length=i)) := by
  induction i generalizing a with
  | zero =>
    rw [arityPR,runChoose]
    cases h:a.eval xs <;> simp [unpack,bit,runConstant,PR.eval]
  | succ j ih =>
    rw [arityPR,runChoose,ih,runTl]
    cases h:a.eval xs <;> simp [unpack,bit,PR.eval]

#print axioms listArgPRExact
#print axioms arityPRExact

def tagPair {n : Nat} (tag : Nat) (a b : PR n) := Aperture.Code.pair (constant tag) (Aperture.Code.pair a b)
def tagOne {n : Nat} (tag : Nat) (a : PR n) := Aperture.Code.pair (constant tag) a
def maxPR {n : Nat} (a b : PR n) := ltIf a b b a
def nonzeroPR {n : Nat} (a : PR n) := chooseZero a .zero (constant 1)
def somePR {n : Nat} (h p : PR n) := inc (Aperture.Code.pair h p)
def rowPR (arity : Nat) (heights : List (PR 1)) (guard result : PR 1) : PR 1 :=
  chooseZero (andPR (arityPR arity (.proj 0))
      (andPR (heights.foldr (fun h a => andPR (nonzeroPR h) a) (constant 1)) guard)) .zero
    (somePR (heights.foldr maxPR (constant 1)) result)
def literalRow0 : PR 1 := rowPR 2 [(one formHeightLiteral (listArgPR 0 (.proj 0))), (one formHeightLiteral (listArgPR 1 (.proj 0)))] (constant 1) (tagPair 3 (listArgPR 0 (.proj 0)) (tagPair 3 (listArgPR 1 (.proj 0)) (listArgPR 0 (.proj 0))))

def literalRow1 : PR 1 := rowPR 3 [(one formHeightLiteral (listArgPR 0 (.proj 0))), (one formHeightLiteral (listArgPR 1 (.proj 0))), (one formHeightLiteral (listArgPR 2 (.proj 0)))] (constant 1) (tagPair 3 (tagPair 3 (listArgPR 0 (.proj 0)) (tagPair 3 (listArgPR 1 (.proj 0)) (listArgPR 2 (.proj 0)))) (tagPair 3 (tagPair 3 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))) (tagPair 3 (listArgPR 0 (.proj 0)) (listArgPR 2 (.proj 0)))))

def literalRow2 : PR 1 := rowPR 2 [(one formHeightLiteral (listArgPR 0 (.proj 0))), (one formHeightLiteral (listArgPR 1 (.proj 0)))] (constant 1) (tagPair 3 (tagPair 3 (tagOne 4 (listArgPR 1 (.proj 0))) (tagOne 4 (listArgPR 0 (.proj 0)))) (tagPair 3 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))))

def literalRow3 : PR 1 := rowPR 3 [(one formHeightLiteral (listArgPR 1 (.proj 0))), (one formHeightLiteral (listArgPR 2 (.proj 0)))] (constant 1) (tagPair 3 (tagPair 5 (listArgPR 0 (.proj 0)) (tagPair 3 (listArgPR 1 (.proj 0)) (listArgPR 2 (.proj 0)))) (tagPair 3 (tagPair 5 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))) (tagPair 5 (listArgPR 0 (.proj 0)) (listArgPR 2 (.proj 0)))))

def literalRow4 : PR 1 := rowPR 2 [(one formHeightLiteral (listArgPR 1 (.proj 0)))] (boolNot (two numFreeLiteral (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0)))) (tagPair 3 (listArgPR 1 (.proj 0)) (tagPair 5 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))))

def literalRow5 : PR 1 := rowPR 3 [(one termHeightLiteral (listArgPR 1 (.proj 0))), (one formHeightLiteral (listArgPR 2 (.proj 0)))] (two safeNumLiteral (Aperture.Code.pair (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))) (listArgPR 2 (.proj 0))) (tagPair 3 (tagPair 5 (listArgPR 0 (.proj 0)) (listArgPR 2 (.proj 0))) (two sub0Literal (Aperture.Code.pair (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))) (listArgPR 2 (.proj 0))))

def literalRow6 : PR 1 := rowPR 3 [(one formHeightLiteral (listArgPR 1 (.proj 0))), (one formHeightLiteral (listArgPR 2 (.proj 0)))] (constant 1) (tagPair 3 (tagPair 6 (listArgPR 0 (.proj 0)) (tagPair 3 (listArgPR 1 (.proj 0)) (listArgPR 2 (.proj 0)))) (tagPair 3 (tagPair 6 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))) (tagPair 6 (listArgPR 0 (.proj 0)) (listArgPR 2 (.proj 0)))))

def literalRow7 : PR 1 := rowPR 2 [(one formHeightLiteral (listArgPR 1 (.proj 0)))] (boolNot (two setFreeLiteral (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0)))) (tagPair 3 (listArgPR 1 (.proj 0)) (tagPair 6 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))))

def literalRow8 : PR 1 := rowPR 3 [(one formHeightLiteral (listArgPR 2 (.proj 0)))] (two safeSetLiteral (Aperture.Code.pair (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))) (listArgPR 2 (.proj 0))) (tagPair 3 (tagPair 6 (listArgPR 0 (.proj 0)) (listArgPR 2 (.proj 0))) (two sub1Literal (Aperture.Code.pair (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))) (listArgPR 2 (.proj 0))))

def literalRow9 : PR 1 := rowPR 1 [(one termHeightLiteral (listArgPR 0 (.proj 0)))] (constant 1) (tagPair 0 (listArgPR 0 (.proj 0)) (listArgPR 0 (.proj 0)))

def literalRow10 : PR 1 := rowPR 4 [(one termHeightLiteral (listArgPR 1 (.proj 0))), (one termHeightLiteral (listArgPR 2 (.proj 0))), (one formHeightLiteral (listArgPR 3 (.proj 0)))] (andPR (two safeNumLiteral (Aperture.Code.pair (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))) (listArgPR 3 (.proj 0))) (two safeNumLiteral (Aperture.Code.pair (listArgPR 0 (.proj 0)) (listArgPR 2 (.proj 0))) (listArgPR 3 (.proj 0)))) (tagPair 3 (tagPair 0 (listArgPR 1 (.proj 0)) (listArgPR 2 (.proj 0))) (tagPair 3 (two sub0Literal (Aperture.Code.pair (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))) (listArgPR 3 (.proj 0))) (two sub0Literal (Aperture.Code.pair (listArgPR 0 (.proj 0)) (listArgPR 2 (.proj 0))) (listArgPR 3 (.proj 0)))))

def literalRow11 : PR 1 := rowPR 1 [(one termHeightLiteral (listArgPR 0 (.proj 0)))] (constant 1) (tagOne 4 (tagPair 0 (tagOne 2 (listArgPR 0 (.proj 0))) (tagOne 1 .zero)))

def literalRow12 : PR 1 := rowPR 2 [(one termHeightLiteral (listArgPR 0 (.proj 0))), (one termHeightLiteral (listArgPR 1 (.proj 0)))] (constant 1) (tagPair 3 (tagPair 0 (tagOne 2 (listArgPR 0 (.proj 0))) (tagOne 2 (listArgPR 1 (.proj 0)))) (tagPair 0 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))))

def literalRow13 : PR 1 := rowPR 1 [(one termHeightLiteral (listArgPR 0 (.proj 0)))] (constant 1) (tagPair 0 (tagPair 3 (listArgPR 0 (.proj 0)) (tagOne 1 .zero)) (listArgPR 0 (.proj 0)))

def literalRow14 : PR 1 := rowPR 2 [(one termHeightLiteral (listArgPR 0 (.proj 0))), (one termHeightLiteral (listArgPR 1 (.proj 0)))] (constant 1) (tagPair 0 (tagPair 3 (listArgPR 0 (.proj 0)) (tagOne 2 (listArgPR 1 (.proj 0)))) (tagOne 2 (tagPair 3 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0)))))

def literalRow15 : PR 1 := rowPR 1 [(one termHeightLiteral (listArgPR 0 (.proj 0)))] (constant 1) (tagPair 0 (tagPair 4 (listArgPR 0 (.proj 0)) (tagOne 1 .zero)) (tagOne 1 .zero))

def literalRow16 : PR 1 := rowPR 2 [(one termHeightLiteral (listArgPR 0 (.proj 0))), (one termHeightLiteral (listArgPR 1 (.proj 0)))] (constant 1) (tagPair 0 (tagPair 4 (listArgPR 0 (.proj 0)) (tagOne 2 (listArgPR 1 (.proj 0)))) (tagPair 3 (tagPair 4 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))) (listArgPR 0 (.proj 0))))

def literalRow17 : PR 1 := rowPR 1 [(one termHeightLiteral (listArgPR 0 (.proj 0)))] (constant 1) (tagOne 4 (tagPair 1 (listArgPR 0 (.proj 0)) (tagOne 1 .zero)))

def literalRow18 : PR 1 := rowPR 2 [(one termHeightLiteral (listArgPR 0 (.proj 0))), (one termHeightLiteral (listArgPR 1 (.proj 0)))] (constant 1) (tagOne 4 (tagPair 3 (tagPair 3 (tagPair 1 (listArgPR 0 (.proj 0)) (tagOne 2 (listArgPR 1 (.proj 0)))) (tagPair 3 (tagOne 4 (tagPair 1 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0)))) (tagPair 0 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0))))) (tagOne 4 (tagPair 3 (tagPair 3 (tagOne 4 (tagPair 1 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0)))) (tagPair 0 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0)))) (tagPair 1 (listArgPR 0 (.proj 0)) (tagOne 2 (listArgPR 1 (.proj 0))))))))

def literalRow19 : PR 1 := rowPR 2 [(one formHeightLiteral (listArgPR 1 (.proj 0)))] (andPR (andPR (one arithLiteral (listArgPR 1 (.proj 0))) (two safeNumLiteral (Aperture.Code.pair (listArgPR 0 (.proj 0)) (tagOne 1 .zero)) (listArgPR 1 (.proj 0)))) (two safeNumLiteral (Aperture.Code.pair (listArgPR 0 (.proj 0)) (tagOne 2 (tagOne 0 (listArgPR 0 (.proj 0))))) (listArgPR 1 (.proj 0)))) (tagPair 3 (two sub0Literal (Aperture.Code.pair (listArgPR 0 (.proj 0)) (tagOne 1 .zero)) (listArgPR 1 (.proj 0))) (tagPair 3 (tagPair 5 (listArgPR 0 (.proj 0)) (tagPair 3 (listArgPR 1 (.proj 0)) (two sub0Literal (Aperture.Code.pair (listArgPR 0 (.proj 0)) (tagOne 2 (tagOne 0 (listArgPR 0 (.proj 0))))) (listArgPR 1 (.proj 0))))) (tagPair 5 (listArgPR 0 (.proj 0)) (listArgPR 1 (.proj 0)))))

def literalRow20 : PR 1 := rowPR 3 [(one formHeightLiteral (listArgPR 2 (.proj 0)))] (andPR (one arithLiteral (listArgPR 2 (.proj 0))) (boolNot (two setFreeLiteral (listArgPR 1 (.proj 0)) (listArgPR 2 (.proj 0))))) (tagOne 4 (tagPair 6 (listArgPR 1 (.proj 0)) (tagOne 4 (tagPair 5 (listArgPR 0 (.proj 0)) (tagOne 4 (tagPair 3 (tagPair 3 (tagPair 2 (tagOne 0 (listArgPR 0 (.proj 0))) (listArgPR 1 (.proj 0))) (listArgPR 2 (.proj 0))) (tagOne 4 (tagPair 3 (listArgPR 2 (.proj 0)) (tagPair 2 (tagOne 0 (listArgPR 0 (.proj 0))) (listArgPR 1 (.proj 0)))))))))))


theorem maxPRExact {n : Nat} (a b : PR n) xs :
    (maxPR a b).eval xs=max (a.eval xs) (b.eval xs) := by
  rw [maxPR,runLt]
  by_cases h:a.eval xs<b.eval xs
  · simp [h,max_eq_right (Nat.le_of_lt h)]
  · simp [h,max_eq_left (Nat.le_of_not_gt h)]

theorem tagPairExact {n : Nat} (i : Nat) (a b : PR n) xs :
    (tagPair i a b).eval xs=L2Logic.CodedOmega.pair i (L2Logic.CodedOmega.pair (a.eval xs) (b.eval xs)) := by
  simp [tagPair,runPair,runConstant]
theorem tagOneExact {n : Nat} (i : Nat) (a : PR n) xs :
    (tagOne i a).eval xs=L2Logic.CodedOmega.pair i (a.eval xs) := by
  simp [tagOne,runPair,runConstant]

theorem rowPRExact (r : AxRow) (heights : List (PR 1)) (guard result : PR 1) (a : Nat)
    (hh : heights.map (fun h=>unary h a)=r.heights (unpack a))
    (hg : unary guard a=bit (r.guard (unpack a)))
    (hr : unary result a=r.conclusion (unpack a)) :
    unary (rowPR r.arity heights guard result) a=infoCode (r.run (unpack a)) := by
  have pos : unary (heights.foldr (fun h acc=>andPR (nonzeroPR h) acc) (constant 1)) a =
      bit ((heights.map (fun h=>unary h a)).all (·>0)) := by
    clear hh hg hr
    induction heights with
    | nil=>rfl
    | cons h hs ih=>
      simp only [List.foldr_cons,List.map_cons,List.all_cons]
      change (andPR (nonzeroPR h) (hs.foldr (fun h acc=>andPR (nonzeroPR h) acc) (constant 1))).eval _=_
      rw [andPR_exact]
      change (if unary (nonzeroPR h) a=0 then 0 else unary (hs.foldr (fun h acc=>andPR (nonzeroPR h) acc) (constant 1)) a)=_
      rw [ih]
      simp [unary,nonzeroPR,runChoose,runConstant,PR.eval]
      by_cases h0:unary h a=0
      · simp_all [bit,unary]
      · have hp:0<unary h a:=Nat.pos_of_ne_zero h0
        simp_all [bit,unary]
  have mx : unary (heights.foldr maxPR (constant 1)) a =
      (heights.map (fun h=>unary h a)).foldr max 1 := by
    clear hh hg hr pos
    induction heights with
    | nil=>rfl
    | cons h hs ih=>
      simp only [List.foldr_cons,List.map_cons,unary,maxPRExact] at *
      rw [ih]
  simp only [rowPR,unary,runChoose,andPR_exact,arityPRExact,somePR,runInc,runPair]
  change (if (if bit (decide ((unpack a).length=r.arity))=0 then 0 else
      if unary (heights.foldr (fun h acc=>andPR (nonzeroPR h) acc) (constant 1)) a=0 then 0 else unary guard a)=0
    then 0 else L2Logic.CodedOmega.pair (unary (heights.foldr maxPR (constant 1)) a) (unary result a)+1)=_
  rw [pos,mx,hh,hg,hr]
  unfold AxRow.run
  by_cases hl:(unpack a).length=r.arity <;>
    cases hv:(r.heights (unpack a)).all (·>0) <;> cases hguard:r.guard (unpack a) <;>
    simp_all [bit,infoCode]



section
attribute [local simp] pairParameter numFreeLiteralExact setFreeLiteral_exact safeNumLiteralExact safeSetLiteralExact sub0LiteralExact sub1LiteralExact arithLiteral_exact
@[local simp] theorem encodeNumeralPair (a b : Nat) : Aperture.Batch.encode a b=L2Logic.CodedOmega.pair a b := rfl
@[local simp] theorem bitTrue : bit true=1 := rfl
@[local simp] theorem bitFalse : bit false=0 := rfl
@[local simp] theorem bitNot (b : Bool) : (if bit b=0 then 1 else 0)=bit (!b) := by cases b <;> rfl
@[local simp] theorem bitAnd (a b : Bool) : (if bit a=0 then 0 else bit b)=bit (a && b) := by cases a <;> cases b <;> rfl
attribute [local simp] listArgPRExact tagPairExact tagOneExact runOne runTwo runPair runConstant runChoose andPR_exact
attribute [local simp] eqC ltC memC impC negC all0C all1C iffC orC ex1C varC zeroC succC addC mulC s0 s1 safe0C safe1C arithC boolNot
@[local simp] theorem oneZero (a : Nat) : cons a Fin.elim0 0=a := rfl
@[local simp] theorem runProjOne (a : Nat) : (PR.proj 0 : PR 1).eval (cons a Fin.elim0)=a := rfl
@[local simp] theorem runZeroOne (a : Nat) : (PR.zero : PR 1).eval (cons a Fin.elim0)=0 := rfl
@[local simp] theorem runTermHeight (a : Nat) :
    termHeightLiteral.eval (cons a Fin.elim0)=termHeightCode a := termHeightLiteral_exact a
@[local simp] theorem runFormHeight (a : Nat) :
    formHeightLiteral.eval (cons a Fin.elim0)=formHeightCode a := formHeightLiteral_exact a
@[local simp] theorem runArith (a : Nat) :
    arithLiteral.eval (cons a Fin.elim0)=bit (arithRaw () a) := arithLiteral_exact a
@[local simp] theorem runSetFree (x a : Nat) :
    setFreeLiteral.eval (cons x (cons a Fin.elim0))=bit (setFree x a) := setFreeLiteral_exact x a
@[local simp] theorem runNumFree (x a : Nat) :
    numFreeLiteral.eval (cons x (cons a Fin.elim0))=bit (numFree x a) := numFreeLiteralExact x a
@[local simp] theorem runSafeNum (x t a : Nat) :
    safeNumLiteral.eval (cons (L2Logic.CodedOmega.pair x t) (cons a Fin.elim0))=bit (safeNum (x,t) a) := safeNumLiteralExact x t a
@[local simp] theorem runSafeSet (x t a : Nat) :
    safeSetLiteral.eval (cons (L2Logic.CodedOmega.pair x t) (cons a Fin.elim0))=bit (safeSet (x,t) a) := safeSetLiteralExact x t a
@[local simp] theorem runSub0 (x t a : Nat) :
    sub0Literal.eval (cons (L2Logic.CodedOmega.pair x t) (cons a Fin.elim0))=sub0Raw (x,t) a := sub0LiteralExact x t a
@[local simp] theorem runSub1 (x t a : Nat) :
    sub1Literal.eval (cons (L2Logic.CodedOmega.pair x t) (cons a Fin.elim0))=sub1Raw (x,t) a := sub1LiteralExact x t a

@[local simp] theorem safeNumPairExact (x t a : Nat) : test safeNumLiteral (L2Logic.CodedOmega.pair x t) a=bit (safeNum (x,t) a) := safeNumLiteralExact x t a
@[local simp] theorem safeSetPairExact (x t a : Nat) : test safeSetLiteral (L2Logic.CodedOmega.pair x t) a=bit (safeSet (x,t) a) := safeSetLiteralExact x t a
@[local simp] theorem sub0PairExact (x t a : Nat) : test sub0Literal (L2Logic.CodedOmega.pair x t) a=sub0Raw (x,t) a := sub0LiteralExact x t a
@[local simp] theorem sub1PairExact (x t a : Nat) : test sub1Literal (L2Logic.CodedOmega.pair x t) a=sub1Raw (x,t) a := sub1LiteralExact x t a
theorem literalRow0Exact (a : Nat) : unary literalRow0 a=infoCode (row0.run (unpack a)) := by
  unfold literalRow0
  apply rowPRExact row0
  all_goals simp [row0,unary]
theorem literalRow1Exact (a : Nat) : unary literalRow1 a=infoCode (row1.run (unpack a)) := by
  unfold literalRow1
  apply rowPRExact row1
  all_goals simp [row1,unary]
theorem literalRow2Exact (a : Nat) : unary literalRow2 a=infoCode (row2.run (unpack a)) := by
  unfold literalRow2
  apply rowPRExact row2
  all_goals simp [row2,unary]
theorem literalRow3Exact (a : Nat) : unary literalRow3 a=infoCode (row3.run (unpack a)) := by
  unfold literalRow3
  apply rowPRExact row3
  all_goals simp [row3,unary]
theorem literalRow4Exact (a : Nat) : unary literalRow4 a=infoCode (row4.run (unpack a)) := by
  unfold literalRow4
  apply rowPRExact row4
  all_goals simp [row4,unary]
theorem literalRow5Exact (a : Nat) : unary literalRow5 a=infoCode (row5.run (unpack a)) := by
  unfold literalRow5
  apply rowPRExact row5
  all_goals simp [row5,unary]
theorem literalRow6Exact (a : Nat) : unary literalRow6 a=infoCode (row6.run (unpack a)) := by
  unfold literalRow6
  apply rowPRExact row6
  all_goals simp [row6,unary]
theorem literalRow7Exact (a : Nat) : unary literalRow7 a=infoCode (row7.run (unpack a)) := by
  unfold literalRow7
  apply rowPRExact row7
  all_goals simp [row7,unary]
theorem literalRow8Exact (a : Nat) : unary literalRow8 a=infoCode (row8.run (unpack a)) := by
  unfold literalRow8
  apply rowPRExact row8
  all_goals simp [row8,unary]
theorem literalRow9Exact (a : Nat) : unary literalRow9 a=infoCode (row9.run (unpack a)) := by
  unfold literalRow9
  apply rowPRExact row9
  all_goals simp [row9,unary]
theorem literalRow10Exact (a : Nat) : unary literalRow10 a=infoCode (row10.run (unpack a)) := by
  unfold literalRow10
  apply rowPRExact row10
  all_goals simp [row10,unary]
theorem literalRow11Exact (a : Nat) : unary literalRow11 a=infoCode (row11.run (unpack a)) := by
  unfold literalRow11
  apply rowPRExact row11
  all_goals simp [row11,unary]
theorem literalRow12Exact (a : Nat) : unary literalRow12 a=infoCode (row12.run (unpack a)) := by
  unfold literalRow12
  apply rowPRExact row12
  all_goals simp [row12,unary]
theorem literalRow13Exact (a : Nat) : unary literalRow13 a=infoCode (row13.run (unpack a)) := by
  unfold literalRow13
  apply rowPRExact row13
  all_goals simp [row13,unary]
theorem literalRow14Exact (a : Nat) : unary literalRow14 a=infoCode (row14.run (unpack a)) := by
  unfold literalRow14
  apply rowPRExact row14
  all_goals simp [row14,unary]
theorem literalRow15Exact (a : Nat) : unary literalRow15 a=infoCode (row15.run (unpack a)) := by
  unfold literalRow15
  apply rowPRExact row15
  all_goals simp [row15,unary]
theorem literalRow16Exact (a : Nat) : unary literalRow16 a=infoCode (row16.run (unpack a)) := by
  unfold literalRow16
  apply rowPRExact row16
  all_goals simp [row16,unary]
theorem literalRow17Exact (a : Nat) : unary literalRow17 a=infoCode (row17.run (unpack a)) := by
  unfold literalRow17
  apply rowPRExact row17
  all_goals simp [row17,unary]
theorem literalRow18Exact (a : Nat) : unary literalRow18 a=infoCode (row18.run (unpack a)) := by
  unfold literalRow18
  apply rowPRExact row18
  all_goals simp [row18,unary]
theorem literalRow19Exact (a : Nat) : unary literalRow19 a=infoCode (row19.run (unpack a)) := by
  unfold literalRow19
  apply rowPRExact row19
  all_goals simp [row19,unary]
theorem literalRow20Exact (a : Nat) : unary literalRow20 a=infoCode (row20.run (unpack a)) := by
  unfold literalRow20
  apply rowPRExact row20
  all_goals simp [row20,unary]
end
#print axioms rowPRExact
end L2Logic.CodedOmega.Literal
