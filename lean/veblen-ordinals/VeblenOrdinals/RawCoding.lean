import VeblenOrdinals.Syntax
import ArithmeticCoding.PRCourse
import ArithmeticCoding.Numeric
import ArithmeticCoding.PairingOrder

/-! Literal PR realization of the intrinsic ternary Veblen notation.
All recursive comparison calls use smaller *numerical* pair codes,
including the mixed-index calls which erase one tail. -/
namespace VeblenNotation.Coding
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open FiniteTrace.PRCourse

def code : Raw → Nat
  | .zero => 0
  | .add a b t => encodeFast (code a) (encodeFast (code b) (code t))+1

@[simp] theorem code_zero : code .zero=0 := rfl
theorem code_add (a b t : Raw) : code (.add a b t)=encode (code a) (encode (code b) (code t))+1 := by
  simp only [code,encodeFast_eq]

theorem decodeIndex_small (n : Nat) : (decodeFast n).1<n+1 := by
  have h := decodeFast_leLeft n
  omega

theorem decodeArg_small (n : Nat) : (decodeFast (decodeFast n).2).1<n+1 := by
  have h := decodeFast_leLeft (decodeFast n).2
  have k := decodeFast_leRight n
  omega

theorem decodeTail_small (n : Nat) : (decodeFast (decodeFast n).2).2<n+1 := by
  have h := decodeFast_leRight (decodeFast n).2
  have k := decodeFast_leRight n
  omega

def read : Nat → Raw
  | 0 => .zero
  | n+1 => .add (read (decodeFast n).1)
      (read (decodeFast (decodeFast n).2).1)
      (read (decodeFast (decodeFast n).2).2)
termination_by n => n
decreasing_by all_goals first | exact decodeIndex_small _ | exact decodeArg_small _ | exact decodeTail_small _

theorem read_code (a : Raw) : read (code a)=a := by
  induction a with
  | zero => rw [code_zero,read]
  | add a b t ia ib it =>
    rw [code_add,read,decodeFast_eq,decoded,decodeFast_eq,decoded,ia,ib,it]

theorem code_read (n : Nat) : code (read n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [read,code_zero]
    | succ n =>
      rw [read,code_add,ih _ (decodeIndex_small _),ih _ (decodeArg_small _),ih _ (decodeTail_small _),
        decodeFast_inverse,decodeFast_inverse]

theorem index_smaller (a b t : Nat) : a<encode a (encode b t)+1 := by
  have h := encode_leLeft a (encode b t)
  omega

theorem arg_smaller (a b t : Nat) : b<encode a (encode b t)+1 := by
  have h := encode_leLeft b t
  have h' := encode_leRight a (encode b t)
  omega

theorem tail_smaller (a b t : Nat) : t<encode a (encode b t)+1 := by
  have h := encode_leRight b t
  have h' := encode_leRight a (encode b t)
  omega

theorem head_le (a b t : Nat) : encode a (encode b 0)+1≤encode a (encode b t)+1 :=
  Nat.succ_le_succ (encode_mono (Nat.le_refl _) (encode_mono (Nat.le_refl _) (Nat.zero_le _)))

def ordCode : Ordering → Nat
  | .eq => 0
  | .lt => 1
  | .gt => 2

def indexCode {k : Nat} (x : PR k) : PR k := one first (one pred x)
def argCode {k : Nat} (x : PR k) : PR k := one first (one second (one pred x))
def tailCode {k : Nat} (x : PR k) : PR k := one second (one second (one pred x))

def headCode {k : Nat} (x : PR k) : PR k :=
  chooseZero x .zero (inc (pair (indexCode x) (pair (argCode x) .zero)))

def leftArg : PR 2 := one first (.proj 0)
def rightArg : PR 2 := one second (.proj 0)
def indexPair : PR 2 := pair (indexCode leftArg) (indexCode rightArg)
def argPair : PR 2 := pair (argCode leftArg) (argCode rightArg)
def leftCross : PR 2 := pair (argCode leftArg) (headCode rightArg)
def rightCross : PR 2 := pair (headCode leftArg) (argCode rightArg)
def tailPair : PR 2 := pair (tailCode leftArg) (tailCode rightArg)

def compareStep : PR 2 :=
  let i := prev indexPair
  let h := chooseZero i (prev argPair)
    (eqIf i (constant 1) (prev leftCross) (prev rightCross))
  chooseZero leftArg (chooseZero rightArg .zero (constant 1))
    (chooseZero rightArg (constant 2) (chooseZero h (prev tailPair) h))

def compareCode : PR 2 := one (course compareStep) (pair (.proj 0) (.proj 1))

theorem compare_at (a b : Nat) :
    test compareCode a b = unary (course compareStep) (encode a b) := by
  unfold compareCode test
  rw [runOne,runPair]
  rfl

theorem indexPair_at (a b t c d u tab : Nat) :
    test indexPair (encode (encode a (encode b t)+1) (encode c (encode d u)+1)) tab=encode a c := by
  unfold test indexPair leftArg rightArg indexCode
  simp only [runPair,runOne,runFirst,runSecond,runPred,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel]

theorem argPair_at (a b t c d u tab : Nat) :
    test argPair (encode (encode a (encode b t)+1) (encode c (encode d u)+1)) tab=encode b d := by
  unfold test argPair leftArg rightArg argCode
  simp only [runPair,runOne,runFirst,runSecond,runPred,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel]

theorem tailPair_at (a b t c d u tab : Nat) :
    test tailPair (encode (encode a (encode b t)+1) (encode c (encode d u)+1)) tab=encode t u := by
  unfold test tailPair leftArg rightArg tailCode
  simp only [runPair,runOne,runFirst,runSecond,runPred,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel]

theorem leftCross_at (a b t c d u tab : Nat) :
    test leftCross (encode (encode a (encode b t)+1) (encode c (encode d u)+1)) tab=
      encode b (encode c (encode d 0)+1) := by
  unfold test leftCross leftArg rightArg headCode indexCode argCode
  simp only [runChoose,runInc,runPair,runOne,runFirst,runSecond,runPred,PR.eval,cons,Fin.cases_zero,
    decoded,Nat.add_sub_cancel,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false]

theorem rightCross_at (a b t c d u tab : Nat) :
    test rightCross (encode (encode a (encode b t)+1) (encode c (encode d u)+1)) tab=
      encode (encode a (encode b 0)+1) d := by
  unfold test rightCross leftArg rightArg headCode indexCode argCode
  simp only [runChoose,runInc,runPair,runOne,runFirst,runSecond,runPred,PR.eval,cons,Fin.cases_zero,
    decoded,Nat.add_sub_cancel,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false]

theorem compare_zero_left (y : Nat) : test compareCode 0 y=if y=0 then 0 else 1 := by
  rw [compare_at,courseCorrect]
  unfold test compareStep leftArg rightArg
  simp only [runChoose,runOne,runFirst,runSecond,runConstant,PR.eval,cons,Fin.cases_zero,decoded]
  rfl

theorem compare_zero_right (x : Nat) (hx : x≠0) : test compareCode x 0=2 := by
  rw [compare_at,courseCorrect]
  unfold test compareStep leftArg rightArg
  simp only [runChoose,runOne,runFirst,runSecond,runConstant,PR.eval,cons,Fin.cases_zero,decoded,ite_eq_right hx]
  rfl

theorem compare_add (a b t c d u : Nat) :
    test compareCode (encode a (encode b t)+1) (encode c (encode d u)+1) =
      let i := test compareCode a c
      let h := if i=0 then test compareCode b d else if i=1 then
        test compareCode b (encode c (encode d 0)+1)
      else test compareCode (encode a (encode b 0)+1) d
      if h=0 then test compareCode t u else h := by
  rw [compare_at,courseCorrect]
  unfold test compareStep
  simp only [runChoose,runEq,runConstant,leftArg,rightArg,runOne,runFirst,runSecond,
    PR.eval,cons,Fin.cases_zero,decoded,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false]
  let q := encode (encode a (encode b t)+1) (encode c (encode d u)+1)
  let tab := pack (values compareStep q)
  change (let i := test (prev indexPair) q tab
    let h := if i=0 then test (prev argPair) q tab else if i=1 then
      test (prev leftCross) q tab else test (prev rightCross) q tab
    if h=0 then test (prev tailPair) q tab else h)=_
  have hi : test indexPair q tab<q := by
    rw [indexPair_at]
    exact encode_lt_left (index_smaller a b t) (Nat.le_of_lt (index_smaller c d u))
  have hb : test argPair q tab<q := by
    rw [argPair_at]
    exact encode_lt_left (arg_smaller a b t) (Nat.le_of_lt (arg_smaller c d u))
  have hl : test leftCross q tab<q := by
    rw [leftCross_at]
    exact encode_lt_left (arg_smaller a b t) (head_le c d u)
  have hg : test rightCross q tab<q := by
    rw [rightCross_at]
    exact encode_lt_right (head_le a b t) (arg_smaller c d u)
  have ht : test tailPair q tab<q := by
    rw [tailPair_at]
    exact encode_lt_left (tail_smaller a b t) (Nat.le_of_lt (tail_smaller c d u))
  rw [prevCorrect _ _ _ hi,prevCorrect _ _ _ hb,prevCorrect _ _ _ hl,prevCorrect _ _ _ hg,prevCorrect _ _ _ ht,
    indexPair_at,argPair_at,leftCross_at,rightCross_at,tailPair_at,
    ←compare_at,←compare_at,←compare_at,←compare_at,←compare_at]
  rfl

theorem compare_exact (x y : Raw) :
    test compareCode (code x) (code y)=ordCode (x.compare y) := by
  induction h : encode (code x) (code y) using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    cases x with
    | zero =>
      cases y with
      | zero => rw [code_zero,compare_zero_left,Raw.compare]; rfl
      | add c d u => rw [code_zero,compare_zero_left,Raw.compare,code_add]; simp [ordCode]
    | add a b t =>
      cases y with
      | zero => rw [code_zero,compare_zero_right _ (by rw [code_add]; omega),Raw.compare]; rfl
      | add c d u =>
        rw [code_add,code_add] at h
        have hi : encode (code a) (code c)<n := by
          rw [←h]; exact encode_lt_left (index_smaller _ _ _) (Nat.le_of_lt (index_smaller _ _ _))
        have hb : encode (code b) (code d)<n := by
          rw [←h]; exact encode_lt_left (arg_smaller _ _ _) (Nat.le_of_lt (arg_smaller _ _ _))
        have hl : encode (code b) (code (.add c d .zero))<n := by
          rw [←h,code_add,code_zero]; exact encode_lt_left (arg_smaller _ _ _) (head_le _ _ _)
        have hg : encode (code (.add a b .zero)) (code d)<n := by
          rw [←h,code_add,code_zero]; exact encode_lt_right (head_le _ _ _) (arg_smaller _ _ _)
        have ht : encode (code t) (code u)<n := by
          rw [←h]; exact encode_lt_left (tail_smaller _ _ _) (Nat.le_of_lt (tail_smaller _ _ _))
        have eLeft : encode (code c) (encode (code d) 0)+1 = code (.add c d .zero) := by
          rw [code_add,code_zero]
        have eRight : encode (code a) (encode (code b) 0)+1 = code (.add a b .zero) := by
          rw [code_add,code_zero]
        rw [code_add,code_add,compare_add,ih _ hi a c rfl,ih _ hb b d rfl,eLeft,
          ih _ hl b (.add c d .zero) rfl,eRight,ih _ hg (.add a b .zero) d rfl,
          ih _ ht t u rfl,Raw.compare]
        cases a.compare c <;> cases b.compare d <;> cases b.compare (.add c d .zero) <;>
          cases (Raw.add a b .zero).compare d <;> rfl


def currentIndex : PR 2 := indexCode (.proj 0)
def currentArg : PR 2 := argCode (.proj 0)
def currentTail : PR 2 := tailCode (.proj 0)

def headNumber (n : Nat) :=
  if n=0 then 0 else encode (decode (n-1)).1 (encode (decode (decode (n-1)).2).1 0)+1

theorem headNumber_exact (t : Raw) : headNumber (code t)=code t.onlyHead := by
  cases t with
  | zero => rfl
  | add a b t =>
    rw [code_add,Raw.onlyHead,code_add,code_zero]
    unfold headNumber
    simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,Nat.add_sub_cancel,decoded]

def validStep : PR 2 :=
  chooseZero (.proj 0) (constant 1)
    (chooseZero (prev currentIndex) .zero
      (chooseZero (prev currentArg) .zero
        (chooseZero (prev currentTail) .zero
          (eqIf (two compareCode currentArg (headCode (.proj 0))) (constant 1)
            (eqIf (two compareCode (headCode currentTail) (headCode (.proj 0))) (constant 2)
              .zero (constant 1))
            .zero))))

def validCode : PR 1 := course validStep

theorem currentIndex_at (a b t tab : Nat) :
    test currentIndex (encode a (encode b t)+1) tab=a := by
  unfold test currentIndex indexCode
  simp only [runOne,runFirst,runPred,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel]

theorem currentArg_at (a b t tab : Nat) :
    test currentArg (encode a (encode b t)+1) tab=b := by
  unfold test currentArg argCode
  simp only [runOne,runFirst,runSecond,runPred,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel]

theorem currentTail_at (a b t tab : Nat) :
    test currentTail (encode a (encode b t)+1) tab=t := by
  unfold test currentTail tailCode
  simp only [runOne,runSecond,runPred,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel]

theorem headCode_eval {k : Nat} (x : PR k) (v : Fin k→Nat) :
    (headCode x).eval v=headNumber (x.eval v) := by
  unfold headCode headNumber indexCode argCode
  simp only [runChoose,runInc,runPair,runOne,runFirst,runSecond,runPred,PR.eval]

theorem valid_zero : unary validCode 0=1 := by
  rw [validCode,courseCorrect]
  unfold test validStep
  simp only [runChoose,runConstant,PR.eval,cons,Fin.cases_zero]
  rfl

theorem valid_add (a b t : Nat) :
    unary validCode (encode a (encode b t)+1) =
      if unary validCode a=0 then 0
      else if unary validCode b=0 then 0
      else if unary validCode t=0 then 0
      else if test compareCode b (encode a (encode b 0)+1)=1 then
        if test compareCode (headNumber t) (encode a (encode b 0)+1)=2 then 0 else 1
      else 0 := by
  rw [validCode,courseCorrect]
  unfold test validStep
  simp only [runChoose,runEq,runConstant,runTwo,headCode_eval,currentIndex,currentArg,currentTail,
    indexCode,argCode,tailCode,runOne,runFirst,runSecond,runPred,PR.eval,cons,Fin.cases_zero,
    decoded,Nat.add_sub_cancel,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,headNumber]
  -- The outer head is fully decoded; leave the possible zero tail intact.
  let q := encode a (encode b t)+1
  let tab := pack (values validStep q)
  change (if test (prev currentIndex) q tab=0 then 0
    else if test (prev currentArg) q tab=0 then 0
    else if test (prev currentTail) q tab=0 then 0
    else if test compareCode b (encode a (encode b 0)+1)=1 then
      if test compareCode (headNumber t) (encode a (encode b 0)+1)=2 then 0 else 1
    else 0)=_
  have ha : test currentIndex q tab<q := by rw [currentIndex_at]; exact index_smaller _ _ _
  have hb : test currentArg q tab<q := by rw [currentArg_at]; exact arg_smaller _ _ _
  have ht : test currentTail q tab<q := by rw [currentTail_at]; exact tail_smaller _ _ _
  rw [prevCorrect _ _ _ ha,prevCorrect _ _ _ hb,prevCorrect _ _ _ ht,currentIndex_at,currentArg_at,currentTail_at]
  rfl

theorem ordCode_one (o : Ordering) : ordCode o=1 ↔ o=.lt := by cases o <;> decide
theorem ordCode_two (o : Ordering) : ordCode o=2 ↔ o=.gt := by cases o <;> decide

theorem normalBit (a b c : Bool) (p q : Ordering) :
    (if (if a then (1:Nat) else 0)=0 then 0
      else if (if b then (1:Nat) else 0)=0 then 0
      else if (if c then (1:Nat) else 0)=0 then 0
      else if p=.lt then if q=.gt then 0 else 1 else 0) =
      if a && b && c && (p==.lt) && !(q==.gt) then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> rfl

theorem valid_exact (x : Raw) :
    unary validCode (code x)=if x.normalCheck then 1 else 0 := by
  induction x with
  | zero => exact valid_zero
  | add a b t ia ib it =>
    have eHead : encode (code a) (encode (code b) 0)+1=code (.add a b .zero) := by rw [code_add,code_zero]
    rw [code_add,valid_add,ia,ib,it,eHead,headNumber_exact,compare_exact,compare_exact]
    simp only [ordCode_one,ordCode_two,Raw.normalCheck]
    exact normalBit _ _ _ _ _

def strictCode : PR 2 :=
  chooseZero (one validCode (.proj 0)) .zero
    (chooseZero (one validCode (.proj 1)) .zero
      (eqIf (two compareCode (.proj 0) (.proj 1)) (constant 1) (constant 1) .zero))

theorem strict_exact (x y : Raw) :
    test strictCode (code x) (code y)=
      if x.normalCheck && y.normalCheck && (x.compare y == .lt) then 1 else 0 := by
  unfold test strictCode
  simp only [runChoose,runOne,runTwo,runEq,runConstant,PR.eval,cons,Fin.cases_zero,
    show (1:Fin 2)=Fin.succ 0 from rfl,Fin.cases_succ,valid_exact,compare_exact,ordCode_one]
  cases hx : x.normalCheck <;> cases hy : y.normalCheck <;> cases hc : x.compare y <;> simp_all

theorem numeric_valid (n : Nat) :
    unary validCode n=if (read n).normalCheck then 1 else 0 := by
  rw [←code_read n,valid_exact,read_code]

theorem numeric_strict (a b : Nat) :
    test strictCode a b =
      if (read a).normalCheck && (read b).normalCheck && ((read a).compare (read b) == .lt) then 1 else 0 := by
  rw [←code_read a,←code_read b,strict_exact,read_code,read_code]

#print axioms read_code
#print axioms code_read
#print axioms compare_exact
#print axioms valid_exact
#print axioms strict_exact
#print axioms numeric_valid
#print axioms numeric_strict
end VeblenNotation.Coding
