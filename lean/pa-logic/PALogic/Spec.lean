/-!
# Self-Contained Specification: Binary Beeping & Marked TMs and First-Order PA

This file is the auditable specification base (`import Init` only):
1. Standard deterministic 1-tape, 2-way infinite, 2-symbol (`Bool`) left/right
   Turing machines (`Machine`), including both state-entry beeping and
   single-marked-transition beeping (`MarkedBeepAt`, `MarkedBeepsInfinitelyOften`,
   `markedBeepCount`, `MarkedBeepsInfinitelyManyTimes`), plus an exact parser
   `parseMarkedMachine` for repository `.tm` files (`entry q0\nmark q3 0\n...`).
2. Standard first-order Peano Arithmetic (`PA`) over `{0, S, +, ×, =, <}` and
   uniform Gödel-β state-entry and marked-transition trace formulas (`beepAtForm`,
   `beepsInfinitelyOftenForm`, `notEventuallySilentForm`, `seenByForm`,
   `beepsInfinitelyManyTimesForm`, `markedBeepAtForm`,
   `markedBeepsInfinitelyOftenForm`, `markedNotEventuallySilentForm`,
   `markedSeenByForm`, `markedBeepsInfinitelyManyTimesForm`).
   (Classical second-order `L2` and `Π¹₁-CA + BI` live in the sibling package `lean/l2-logic/`.)
-/
set_option autoImplicit false

namespace PALogic.Spec

/-! ## 1. Two-Way Infinite Binary Turing Machines & Marked Transitions -/

inductive Dir where
  | L | R
  deriving DecidableEq, Repr

def Dir.stepHead : Dir → Int → Int
  | .L, h => h - 1
  | .R, h => h + 1

/-- One transition arm: written symbol, head move, and next working state (`none` = Halt). -/
structure Trans where
  write : Bool
  dir   : Dir
  next  : Option Nat
  deriving DecidableEq, Repr

/-- Transition table: state `q` has `(onFalse, onTrue)`. -/
abbrev Table := List (Trans × Trans)

/-- Complete binary Turing machine specification with blank-start state `entry`. -/
structure Machine where
  entry : Nat
  table : Table
  deriving DecidableEq, Repr

structure Config where
  state : Option Nat
  head  : Int
  tape  : Int → Bool

def initConfig (M : Machine) : Config :=
  { state := some M.entry, head := 0, tape := fun _ => false }

def lookupRow (T : Table) : Nat → Option (Trans × Trans)
  | 0 => match T with | [] => none | r :: _ => some r
  | q + 1 => match T with | [] => none | _ :: rs => lookupRow rs q

def step (M : Machine) (c : Config) : Config :=
  match c.state with
  | none => c
  | some q =>
    match lookupRow M.table q with
    | none => { c with state := none }
    | some (tr0, tr1) =>
      let tr := if c.tape c.head then tr1 else tr0
      { state := tr.next
      , head  := tr.dir.stepHead c.head
      , tape  := fun p => if p = c.head then tr.write else c.tape p }

def run (M : Machine) : Nat → Config
  | 0     => initConfig M
  | t + 1 => step M (run M t)

/-- State-visit convention: transition `t` enters working state `qBeep`. -/
def BeepAt (M : Machine) (qBeep : Nat) (t : Nat) : Prop :=
  (run M (t + 1)).state = some qBeep

def BeepsInfinitelyOften (M : Machine) (qBeep : Nat) : Prop :=
  ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ BeepAt M qBeep t

def beepCount (M : Machine) (qBeep : Nat) : Nat → Nat
  | 0     => 0
  | t + 1 => beepCount M qBeep t + (if (run M (t + 1)).state == some qBeep then 1 else 0)

def BeepsInfinitelyManyTimes (M : Machine) (qBeep : Nat) : Prop :=
  ∀ n : Nat, ∃ t : Nat, n < beepCount M qBeep t

/-- Single-marked-transition convention: step `t` (starting from `run M t`) fires
    the marked read arm `(qMark, symMark)`, matching `Shared.Beeping.Machines.Machine.singleMarked`. -/
def MarkedBeepAt (M : Machine) (qMark : Nat) (symMark : Bool) (t : Nat) : Prop :=
  (run M t).state = some qMark ∧ (run M t).tape (run M t).head = symMark

/-- `M` fires the marked transition `(qMark, symMark)` at arbitrarily large times. -/
def MarkedBeepsInfinitelyOften (M : Machine) (qMark : Nat) (symMark : Bool) : Prop :=
  ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ MarkedBeepAt M qMark symMark t

/-- Number of steps in `0 .. t-1` at which `M` fires the marked transition `(qMark, symMark)`. -/
def markedBeepCount (M : Machine) (qMark : Nat) (symMark : Bool) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    markedBeepCount M qMark symMark t +
      if ((run M t).state == some qMark) && ((run M t).tape (run M t).head == symMark)
      then 1 else 0

/-- `M` accumulates arbitrarily many firings of `(qMark, symMark)`. -/
def MarkedBeepsInfinitelyManyTimes (M : Machine) (qMark : Nat) (symMark : Bool) : Prop :=
  ∀ n : Nat, ∃ t : Nat, n < markedBeepCount M qMark symMark t

/-- Trivial 1-state positive-control machine that fires `(0, false)` on every step from blank. -/
def trivialBeeper : Machine :=
  { entry := 0
  , table := [({ write := false, dir := .R, next := some 0 },
               { write := false, dir := .R, next := some 0 })] }

/-! ### Exact Text Parser for Marked `.tm` Files (`entry q0` / `mark q3 0` / `qi 0Lqj 1Rqk`) -/

def splitBy (delim : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitBy delim cs with
    | [] => [[c]]
    | w :: ws => if c = delim then [] :: w :: ws else (c :: w) :: ws

def parseDigit : Char → Option Nat
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | _   => none

def parseNatAux : Nat → List Char → Option Nat
  | acc, [] => some acc
  | acc, c :: cs =>
    match parseDigit c with
    | none => none
    | some d => parseNatAux (10 * acc + d) cs

def parseNat : List Char → Option Nat
  | [] => none
  | cs => parseNatAux 0 cs

def parseTrans : List Char → Option Trans
  | b :: d :: rest =>
    let wOpt := if b = '0' then some false else if b = '1' then some true else none
    let dOpt := if d = 'L' then some Dir.L else if d = 'R' then some Dir.R else none
    let qOpt : Option (Option Nat) :=
      if rest = ['H'] then some none else Option.map some (parseNat rest)
    match wOpt, dOpt, qOpt with
    | some w, some dir, some nxt => some { write := w, dir := dir, next := nxt }
    | _, _, _ => none
  | _ => none

def parseTableRows : Nat → List (List Char) → Option Table
  | _, [] => some []
  | idx, line :: lines =>
    match (splitBy ' ' line).filter (fun w => !w.isEmpty) with
    | [qStr, a0Str, a1Str] =>
      match parseNat qStr, parseTrans a0Str, parseTrans a1Str, parseTableRows (idx + 1) lines with
      | some q, some tr0, some tr1, some rest =>
        if q = idx then some ((tr0, tr1) :: rest) else none
      | _, _, _, _ => none
    | _ => none

def parseMachine (text : String) : Option Machine :=
  let clean := text.toList.filter (fun c => c != '\r')
  match (splitBy '\n' clean).filter (fun l => !l.isEmpty) with
  | hdr :: rows =>
    match splitBy '=' hdr with
    | [['e','n','t','r','y'], eStr] =>
      match parseNat eStr, parseTableRows 0 rows with
      | some e, some tbl => some { entry := e, table := tbl }
      | _, _ => none
    | _ => none
  | [] => none


def parseQState : List Char → Option Nat
  | 'q' :: cs => parseNat cs
  | _ => none

def parseBit : List Char → Option Bool
  | ['0'] => some false
  | ['1'] => some true
  | _ => none

def parseQTrans : List Char → Option Trans
  | b :: d :: rest =>
    let wOpt := if b = '0' then some false else if b = '1' then some true else none
    let dOpt := if d = 'L' then some Dir.L else if d = 'R' then some Dir.R else none
    let qOpt : Option (Option Nat) :=
      if rest = ['H'] then some none else Option.map some (parseQState rest)
    match wOpt, dOpt, qOpt with
    | some w, some dir, some nxt => some { write := w, dir := dir, next := nxt }
    | _, _, _ => none
  | _ => none

def parseQTableRows : Nat → List (List Char) → Option Table
  | _, [] => some []
  | idx, line :: lines =>
    match (splitBy ' ' line).filter (fun w => !w.isEmpty) with
    | [qStr, a0Str, a1Str] =>
      match parseQState qStr, parseQTrans a0Str, parseQTrans a1Str, parseQTableRows (idx + 1) lines with
      | some q, some tr0, some tr1, some rest =>
        if q = idx then some ((tr0, tr1) :: rest) else none
      | _, _, _, _ => none
    | _ => none

/-- Parse a `.tm` file with `entry q<e>`, `mark q<m> <0|1>`, and rows `q<i> <arm0> <arm1>`. -/
def parseMarkedMachine (text : String) : Option (Machine × Nat × Bool) :=
  let clean := text.toList.filter (fun c => c != '\r')
  match (splitBy '\n' clean).filter (fun l => !l.isEmpty) with
  | hdr1 :: hdr2 :: rows =>
    let w1 := (splitBy ' ' hdr1).filter (fun w => !w.isEmpty)
    let w2 := (splitBy ' ' hdr2).filter (fun w => !w.isEmpty)
    match w1, w2 with
    | [['e','n','t','r','y'], eStr], [['m','a','r','k'], mStr, bStr] =>
      match parseQState eStr, parseQState mStr, parseBit bStr, parseQTableRows 0 rows with
      | some e, some qm, some sym, some tbl =>
        some ({ entry := e, table := tbl }, qm, sym)
      | _, _, _, _ => none
    | _, _ => none
  | _ => none

/-! ## 2. First-Order Peano Arithmetic (`{0, S, +, ×, =, <}`) -/

namespace PA

inductive Term where
  | var  : Nat → Term
  | zero : Term
  | succ : Term → Term
  | add  : Term → Term → Term
  | mul  : Term → Term → Term
  deriving DecidableEq, Repr

def Term.num : Nat → Term
  | 0     => .zero
  | n + 1 => .succ (.num n)

def Term.vars : Term → List Nat
  | .var i   => [i]
  | .zero    => []
  | .succ t  => t.vars
  | .add t u => t.vars ++ u.vars
  | .mul t u => t.vars ++ u.vars

def Term.subst (t : Term) (x : Nat) (s : Term) : Term :=
  match t with
  | .var j   => if j = x then s else .var j
  | .zero    => .zero
  | .succ t  => .succ (t.subst x s)
  | .add t u => .add (t.subst x s) (u.subst x s)
  | .mul t u => .mul (t.subst x s) (u.subst x s)

abbrev Env := Nat → Nat

def Env.update (env : Env) (x val : Nat) : Env :=
  fun y => if y = x then val else env y

def Term.eval (env : Env) : Term → Nat
  | .var i   => env i
  | .zero    => 0
  | .succ t  => t.eval env + 1
  | .add t u => t.eval env + u.eval env
  | .mul t u => t.eval env * u.eval env

inductive Form where
  | eq  : Term → Term → Form
  | lt  : Term → Term → Form
  | imp : Form → Form → Form
  | neg : Form → Form
  | all : Nat → Form → Form
  deriving DecidableEq, Repr

def Form.bot : Form := .neg (.eq .zero .zero)
def Form.top : Form := .eq .zero .zero
def Form.or  (p q : Form) : Form := .imp (.neg p) q
def Form.and (p q : Form) : Form := .neg (.imp p (.neg q))
def Form.iff (p q : Form) : Form := .and (.imp p q) (.imp q p)
def Form.ex  (x : Nat) (p : Form) : Form := .neg (.all x (.neg p))
def Form.le  (t u : Term) : Form := .lt t (.succ u)
def Form.bAll (x : Nat) (bound : Term) (p : Form) : Form :=
  .all x (.imp (.lt (.var x) bound) p)
def Form.bEx (x : Nat) (bound : Term) (p : Form) : Form :=
  .ex x (.and (.lt (.var x) bound) p)

def Form.freeVars : Form → List Nat
  | .eq t u  => t.vars ++ u.vars
  | .lt t u  => t.vars ++ u.vars
  | .imp p q => p.freeVars ++ q.freeVars
  | .neg p   => p.freeVars
  | .all x p => p.freeVars.filter (fun v => v != x)

def SafeSubst (x : Nat) (s : Term) : Form → Prop
  | .eq _ _  => True
  | .lt _ _  => True
  | .imp p q => SafeSubst x s p ∧ SafeSubst x s q
  | .neg p   => SafeSubst x s p
  | .all y p => y = x ∨ (y ∉ s.vars ∧ SafeSubst x s p)

def Form.subst (p : Form) (x : Nat) (s : Term) : Form :=
  match p with
  | .eq t u  => .eq (t.subst x s) (u.subst x s)
  | .lt t u  => .lt (t.subst x s) (u.subst x s)
  | .imp p q => .imp (p.subst x s) (q.subst x s)
  | .neg p   => .neg (p.subst x s)
  | .all y p => if y = x then .all y p else .all y (p.subst x s)

def Form.holds (env : Env) : Form → Prop
  | .eq t u  => t.eval env = u.eval env
  | .lt t u  => t.eval env < u.eval env
  | .imp p q => p.holds env → q.holds env
  | .neg p   => ¬ p.holds env
  | .all x p => ∀ v : Nat, p.holds (env.update x v)

def SentenceTrue (p : Form) : Prop :=
  ∀ env : Env, p.holds env

def inductionAx (x : Nat) (p : Form) : Form :=
  .imp (p.subst x .zero)
    (.imp (.all x (.imp p (p.subst x (.succ (.var x))))) (.all x p))

/-- Standard Hilbert calculus for classical first-order Peano Arithmetic. -/
inductive Derives : Form → Prop
  | mp   {p q : Form} : Derives (.imp p q) → Derives p → Derives q
  | gen  (x : Nat) {p : Form} : Derives p → Derives (.all x p)
  | k1   (p q : Form) : Derives (.imp p (.imp q p))
  | k2   (p q r : Form) :
      Derives (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | k3   (p q : Form) :
      Derives (.imp (.imp (.neg q) (.neg p)) (.imp p q))
  | allDist (x : Nat) (p q : Form) :
      Derives (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q)))
  | allVacuous (x : Nat) (p : Form) (hx : x ∉ p.freeVars) :
      Derives (.imp p (.all x p))
  | allElim (x : Nat) (t : Term) (p : Form) (h : SafeSubst x t p) :
      Derives (.imp (.all x p) (p.subst x t))
  | eqRefl (t : Term) : Derives (.eq t t)
  | eqSubst (x : Nat) (t u : Term) (p : Form)
      (ht : SafeSubst x t p) (hu : SafeSubst x u p) :
      Derives (.imp (.eq t u) (.imp (p.subst x t) (p.subst x u)))
  | pa1 (t : Term) : Derives (.neg (.eq (.succ t) .zero))
  | pa2 (t u : Term) : Derives (.imp (.eq (.succ t) (.succ u)) (.eq t u))
  | pa3 (t : Term) : Derives (.eq (.add t .zero) t)
  | pa4 (t u : Term) : Derives (.eq (.add t (.succ u)) (.succ (.add t u)))
  | pa5 (t : Term) : Derives (.eq (.mul t .zero) .zero)
  | pa6 (t u : Term) : Derives (.eq (.mul t (.succ u)) (.add (.mul t u) t))
  | ltZero (t : Term) : Derives (.neg (.lt t .zero))
  | ltSucc (t u : Term) :
      Derives (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u)))
  | ind (x : Nat) (p : Form)
      (h0 : SafeSubst x .zero p) (hs : SafeSubst x (.succ (.var x)) p) :
      Derives (inductionAx x p)

end PA

/-! ## 3. Uniform First-Order Arithmetic Trace Encodings -/

namespace TraceEncoding
open PA

def bitNat : Bool → Nat
  | false => 0
  | true  => 1

def optStateNat : Option Nat → Nat
  | none   => 0
  | some q => q + 1

def disjList : List Form → Form
  | []      => .bot
  | [f]     => f
  | f :: fs => .or f (disjList fs)

def conjList : List Form → Form
  | []      => .top
  | [f]     => f
  | f :: fs => .and f (conjList fs)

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
