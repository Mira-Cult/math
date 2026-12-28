import PALogic.Machine
import PALogic.FormulaLists

/-! # Arithmetic encodings of state and marked machine traces -/
set_option autoImplicit false

namespace PALogic.Spec

namespace TraceEncoding
open PA

def bitNat : Bool → Nat
  | false => 0
  | true  => 1

def optStateNat : Option Nat → Nat
  | none   => 0
  | some q => q + 1

/-- Gödel's β-predicate: `val = b mod (1 + (idx + 1) * c)` using quotient binder `var 11`. -/
def betaForm (b c idx val : Term) : Form :=
  let modTerm := .add (.num 1) (.mul (.add idx (.num 1)) c)
  .and (.lt val modTerm)
    (.bEx 11 (.succ b) (.eq b (.add (.mul (.var 11) modTerm) val)))

def transArmForm (q : Nat) (readBit : Bool) (tr : Trans) : Form :=
  let s    := Term.var 12
  let l    := Term.var 13
  let s'   := Term.var 16
  let l'   := Term.var 17
  let r'   := Term.var 18
  let u    := Term.var 20
  let v    := Term.var 21
  let bitL := Term.var 22
  let bitR := Term.var 23
  let wTerm := Term.num (bitNat tr.write)
  let two := Term.num 2
  let tapeEq :=
    match tr.dir with
    | .R => Form.and (.eq l' (.add (.mul two l) wTerm)) (.eq r' v)
    | .L => Form.and (.eq l' u)
              (.eq r' (.add (.mul two (.add (.mul two v) wTerm)) bitL))
  conjList
    [ .eq s (.num (q + 1))
    , .eq bitR (.num (bitNat readBit))
    , .eq s' (.num (optStateNat tr.next))
    , tapeEq ]

def tableArms : Nat → Table → List Form
  | _, [] => []
  | q, (tr0, tr1) :: rest =>
    transArmForm q false tr0 :: transArmForm q true tr1 :: tableArms (q + 1) rest

def stepForm3 (M : Machine) : Form :=
  let s := Term.var 12; let l := Term.var 13; let r := Term.var 14
  let s' := Term.var 16; let l' := Term.var 17; let r' := Term.var 18
  let u := Term.var 20; let v := Term.var 21; let bitL := Term.var 22; let bitR := Term.var 23
  let two := Term.num 2
  let haltSink := conjList [.eq s .zero, .eq s' .zero, .eq l' l, .eq r' r]
  let outOfBounds := conjList [.le (.num (M.table.length + 1)) s, .eq s' .zero, .eq l' l, .eq r' r]
  .bEx 20 (.succ l) <| .bEx 21 (.succ r) <| .bEx 22 two <| .bEx 23 two <|
    conjList
      [ .eq l (.add (.mul two u) bitL)
      , .eq r (.add (.mul two v) bitR)
      , disjList (haltSink :: outOfBounds :: tableArms 0 M.table) ]

def beepAtForm (M : Machine) (qBeep : Nat) (tTerm : Term) : Form :=
  let bs := Term.var 2; let cs := Term.var 3
  let bl := Term.var 4; let cl := Term.var 5
  let br := Term.var 6; let cr := Term.var 7
  let tSucc := Term.succ tTerm
  let rowBnd := Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add cs (.add cl cr)))))
  let init3 := conjList
    [ betaForm bs cs .zero (.num (M.entry + 1))
    , betaForm bl cl .zero .zero
    , betaForm br cr .zero .zero ]
  let decode3 (idx : Term) (base : Nat) : Form :=
    conjList
      [ betaForm bs cs idx (.var base)
      , betaForm bl cl idx (.var (base + 1))
      , betaForm br cr idx (.var (base + 2)) ]
  let steps3 :=
    Form.bAll 10 tSucc <|
      .bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <|
      .bEx 16 rowBnd <| .bEx 17 rowBnd <| .bEx 18 rowBnd <|
        conjList [decode3 (.var 10) 12, decode3 (.succ (.var 10)) 16, stepForm3 M]
  let final3 := betaForm bs cs tSucc (.num (qBeep + 1))
  .ex 2 <| .ex 3 <| .ex 4 <| .ex 5 <| .ex 6 <| .ex 7 <|
    conjList [init3, steps3, final3]

def beepsInfinitelyOftenForm (M : Machine) (qBeep : Nat) : Form :=
  .all 0 (.ex 1 (.and (.le (.var 0) (.var 1)) (beepAtForm M qBeep (.var 1))))

def beepAtNumeralForm (M : Machine) (qBeep t : Nat) : Form :=
  beepAtForm M qBeep (.num t)

/-- Negated-`EventuallySilent` PA sentence for state-visit beeping `(M, qBeep)`:
    `¬ ∃ T, ∀ t, T ≤ t → ¬ beepAtForm M qBeep t`. -/
def notEventuallySilentForm (M : Machine) (qBeep : Nat) : Form :=
  .neg (.ex 0 (.all 1 (.imp (.le (.var 0) (.var 1))
    (.neg (beepAtForm M qBeep (.var 1))))))

def countStepForm (qBeep : Nat) : Form :=
  let s' := Term.var 16; let k := Term.var 15; let k' := Term.var 19
  let qTerm := Term.num (qBeep + 1)
  disjList
    [ .and (.eq s' qTerm) (.eq k' (.succ k))
    , .and (.lt s' qTerm) (.eq k' k)
    , .and (.lt qTerm s') (.eq k' k) ]

def seenByForm (M : Machine) (qBeep : Nat) (nTerm tTerm : Term) : Form :=
  let bs := Term.var 2; let cs := Term.var 3
  let bl := Term.var 4; let cl := Term.var 5
  let br := Term.var 6; let cr := Term.var 7
  let bk := Term.var 8; let ck := Term.var 9
  let rowBnd := Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tTerm) (.add (.num 1) (.add cs (.add cl (.add cr ck))))))
  let init4 := conjList
    [ betaForm bs cs .zero (.num (M.entry + 1))
    , betaForm bl cl .zero .zero
    , betaForm br cr .zero .zero
    , betaForm bk ck .zero .zero ]
  let decode4 (idx : Term) (base : Nat) : Form :=
    conjList
      [ betaForm bs cs idx (.var base)
      , betaForm bl cl idx (.var (base + 1))
      , betaForm br cr idx (.var (base + 2))
      , betaForm bk ck idx (.var (base + 3)) ]
  let steps4 :=
    Form.bAll 10 tTerm <|
      .bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <| .bEx 15 rowBnd <|
      .bEx 16 rowBnd <| .bEx 17 rowBnd <| .bEx 18 rowBnd <| .bEx 19 rowBnd <|
        conjList [decode4 (.var 10) 12, decode4 (.succ (.var 10)) 16, stepForm3 M, countStepForm qBeep]
  let final4 :=
    .bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <| .bEx 15 rowBnd <|
      .and (decode4 tTerm 12) (.lt nTerm (.var 15))
  .ex 2 <| .ex 3 <| .ex 4 <| .ex 5 <| .ex 6 <| .ex 7 <| .ex 8 <| .ex 9 <|
    conjList [init4, steps4, final4]

def beepsInfinitelyManyTimesForm (M : Machine) (qBeep : Nat) : Form :=
  .all 0 (.ex 1 (seenByForm M qBeep (.var 0) (.var 1)))

/-! ### Marked-Transition First-Order Trace Encodings -/

def readZeroForm (rTerm : Term) : Form :=
  .bEx 24 (.succ rTerm) (.eq rTerm (.mul (.num 2) (.var 24)))

def readOneForm (rTerm : Term) : Form :=
  .bEx 24 (.succ rTerm) (.eq rTerm (.add (.mul (.num 2) (.var 24)) (.num 1)))

def readSymForm (symMark : Bool) (rTerm : Term) : Form :=
  if symMark then readOneForm rTerm else readZeroForm rTerm

/-- 3-column β-coded trace for `MarkedBeepAt M qMark symMark tTerm` (`tTerm` uses vars `< 2`). -/
def markedBeepAtForm (M : Machine) (qMark : Nat) (symMark : Bool) (tTerm : Term) : Form :=
  let bs := Term.var 2; let cs := Term.var 3
  let bl := Term.var 4; let cl := Term.var 5
  let br := Term.var 6; let cr := Term.var 7
  let rowBnd := Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tTerm) (.add (.num 1) (.add cs (.add cl cr)))))
  let init3 := conjList
    [ betaForm bs cs .zero (.num (M.entry + 1))
    , betaForm bl cl .zero .zero
    , betaForm br cr .zero .zero ]
  let decode3 (idx : Term) (base : Nat) : Form :=
    conjList
      [ betaForm bs cs idx (.var base)
      , betaForm bl cl idx (.var (base + 1))
      , betaForm br cr idx (.var (base + 2)) ]
  let steps3 :=
    Form.bAll 10 tTerm <|
      .bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <|
      .bEx 16 rowBnd <| .bEx 17 rowBnd <| .bEx 18 rowBnd <|
        conjList [decode3 (.var 10) 12, decode3 (.succ (.var 10)) 16, stepForm3 M]
  let final3 :=
    Form.bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <|
      conjList
        [ decode3 tTerm 12
        , .eq (.var 12) (.num (qMark + 1))
        , readSymForm symMark (.var 14) ]
  .ex 2 <| .ex 3 <| .ex 4 <| .ex 5 <| .ex 6 <| .ex 7 <|
    conjList [init3, steps3, final3]

def markedBeepAtNumeralForm (M : Machine) (qMark : Nat) (symMark : Bool) (t : Nat) : Form :=
  markedBeepAtForm M qMark symMark (.num t)

def markedBeepsInfinitelyOftenForm (M : Machine) (qMark : Nat) (symMark : Bool) : Form :=
  .all 0 (.ex 1 (.and (.le (.var 0) (.var 1)) (markedBeepAtForm M qMark symMark (.var 1))))

def markedNotEventuallySilentForm (M : Machine) (qMark : Nat) (symMark : Bool) : Form :=
  .neg (.ex 0 (.all 1 (.imp (.le (.var 0) (.var 1))
    (.neg (markedBeepAtForm M qMark symMark (.var 1))))))

def markedCountStepForm (qMark : Nat) (symMark : Bool) : Form :=
  let s := Term.var 12
  let r := Term.var 14
  let k := Term.var 15
  let k' := Term.var 19
  let qTerm := Term.num (qMark + 1)
  disjList
    [ .and (.and (.eq s qTerm) (readSymForm symMark r)) (.eq k' (.succ k))
    , .and (.lt s qTerm) (.eq k' k)
    , .and (.lt qTerm s) (.eq k' k)
    , .and (readSymForm (!symMark) r) (.eq k' k) ]

def markedSeenByForm (M : Machine) (qMark : Nat) (symMark : Bool) (nTerm tTerm : Term) : Form :=
  let bs := Term.var 2; let cs := Term.var 3
  let bl := Term.var 4; let cl := Term.var 5
  let br := Term.var 6; let cr := Term.var 7
  let bk := Term.var 8; let ck := Term.var 9
  let rowBnd := Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tTerm) (.add (.num 1) (.add cs (.add cl (.add cr ck))))))
  let init4 := conjList
    [ betaForm bs cs .zero (.num (M.entry + 1))
    , betaForm bl cl .zero .zero
    , betaForm br cr .zero .zero
    , betaForm bk ck .zero .zero ]
  let decode4 (idx : Term) (base : Nat) : Form :=
    conjList
      [ betaForm bs cs idx (.var base)
      , betaForm bl cl idx (.var (base + 1))
      , betaForm br cr idx (.var (base + 2))
      , betaForm bk ck idx (.var (base + 3)) ]
  let steps4 :=
    Form.bAll 10 tTerm <|
      .bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <| .bEx 15 rowBnd <|
      .bEx 16 rowBnd <| .bEx 17 rowBnd <| .bEx 18 rowBnd <| .bEx 19 rowBnd <|
        conjList
          [ decode4 (.var 10) 12
          , decode4 (.succ (.var 10)) 16
          , stepForm3 M
          , markedCountStepForm qMark symMark ]
  let final4 :=
    Form.bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <| .bEx 15 rowBnd <|
      .and (decode4 tTerm 12) (.lt nTerm (.var 15))
  .ex 2 <| .ex 3 <| .ex 4 <| .ex 5 <| .ex 6 <| .ex 7 <| .ex 8 <| .ex 9 <|
    conjList [init4, steps4, final4]

def markedBeepsInfinitelyManyTimesForm (M : Machine) (qMark : Nat) (symMark : Bool) : Form :=
  .all 0 (.ex 1 (markedSeenByForm M qMark symMark (.var 0) (.var 1)))

end TraceEncoding

export TraceEncoding
  (beepAtForm beepsInfinitelyOftenForm beepAtNumeralForm notEventuallySilentForm seenByForm beepsInfinitelyManyTimesForm
   readZeroForm readOneForm readSymForm markedBeepAtForm markedBeepAtNumeralForm
   markedBeepsInfinitelyOftenForm markedNotEventuallySilentForm
   markedCountStepForm markedSeenByForm markedBeepsInfinitelyManyTimesForm)


end PALogic.Spec
