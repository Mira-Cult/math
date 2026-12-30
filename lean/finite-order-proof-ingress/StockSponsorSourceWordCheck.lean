import SourceProofTransport.Indexed.StockIndexedSourcePRBounds
import SourceProofTransport.Indexed.StockIndexedUnifiedPRTable
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawRoles
import SourceProofTransport.Indexed.StockIndexedSourcePREquality

/-! Bounded structural recognizer for the six original source code sorts.
This is intentionally stricter than the projection-only inference interpreter:
a missing or extra field and an out-of-range PA axiom are rejected. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceWordCheck
open Aperture.Bridge (PR test)
open Aperture.Code (unary one chooseZero eqIf ltIf pred first second)
open Aperture.Batch (encode decode decoded)
open Aperture.KB (pack)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (node proof number term form seq ax)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic (field fieldRun inspectWord inspectVec)
open StockIndexedUnifiedPRTable (priorPR priorEval OnTable appendPR courseCorrect
  vecSurj inVecStrict leEncodeLeft leEncodeRight)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)
open StockIndexedSourcePRBounds (packVec)

inductive Kind
  | numeral | term | formula | forms | sequent | proof
  deriving DecidableEq, Repr

def Kind.index : Kind → Nat
  | .numeral => 0 | .term => 1 | .formula => 2
  | .forms => 3 | .sequent => 4 | .proof => 5

inductive Slot
  | scalar | paCode | child (kind : Kind)
  deriving DecidableEq, Repr

abbrev Rule := Nat × List Slot

def clauses : Kind → List Rule
  | .numeral => [(0,[.scalar]),(1,[]),(2,[.child .numeral]),
      (3,[.child .numeral,.child .numeral]),(4,[.child .numeral,.child .numeral])]
  | .term => [(0,[.child .numeral]),(1,[.scalar,.scalar])]
  | .formula => [(0,[]),(1,[.scalar,.child .term,.child .term]),
      (2,[.scalar,.child .term,.child .term]),(3,[.child .formula]),
      (4,[.child .formula,.child .formula]),(5,[.child .formula,.child .formula]),
      (6,[.child .formula,.child .formula]),(7,[.scalar,.child .formula]),
      (8,[.scalar,.child .formula])]
  | .proof => [(0,[.child .formula]),(1,[]),
      (2,[.child .formula,.child .proof]),(3,[.child .formula,.child .proof]),
      (4,[.child .proof]),(5,[.child .proof]),(6,[.scalar,.child .proof]),
      (7,[.scalar,.child .proof]),(8,[.child .formula,.child .proof,.child .proof]),
      (9,[.child .proof]),(10,[.child .proof]),(11,[.child .proof,.child .proof]),
      (12,[.child .proof]),(13,[.child .formula,.child .proof]),
      (14,[.child .formula,.child .proof]),(15,[.child .proof,.child .proof]),
      (16,[.child .proof,.child .proof]),(17,[.child .formula,.child .proof]),
      (18,[.child .formula,.child .proof]),(19,[.scalar,.child .formula,.child .term,.child .proof]),
      (20,[.scalar,.child .formula,.child .sequent,.child .proof]),
      (21,[.scalar,.child .formula,.child .term,.child .proof]),
      (22,[.scalar,.child .formula,.child .sequent,.child .proof]),
      (23,[.scalar,.child .formula]),(24,[.scalar]),(25,[.child .formula]),
      (26,[.scalar,.child .term]),(27,[.scalar,.child .term,.child .term,.child .formula]),
      (28,[.paCode])]
  | .forms | .sequent => []

def readChild {n : Nat} (kind : Kind) (here code table : PR n) : PR n :=
  field (priorPR here code table) kind.index

def gateSlots {n : Nat} (here table payload : PR n) :
    Nat → List Slot → PR n → PR n
  | _,[],yes => yes
  | i,.scalar::rest,yes => gateSlots here table payload (i+1) rest yes
  | i,.paCode::rest,yes =>
    ltIf (field payload i) (constant 6) (gateSlots here table payload (i+1) rest yes) .zero
  | i,.child k::rest,yes =>
    eqIf (readChild k here (field payload i) table) (constant 1)
      (gateSlots here table payload (i+1) rest yes) .zero

def gates {n : Nat} (here tab payload : PR n) (slots : List Slot) : PR n :=
  eqIf (one lenPR payload) (constant slots.length)
    (gateSlots here tab payload 0 slots (constant 1)) .zero

def dispatch {n : Nat} (here tab tag payload : PR n) : List Rule → PR n
  | [] => .zero
  | (j,slots)::r => eqIf tag (constant j) (gates here tab payload slots)
      (dispatch here tab tag payload r)

def checkAt {n : Nat} (w t : PR n) (kind : Kind) : PR n :=
  let wp := one pred w
  match kind with
  | .forms => chooseZero w (constant 1)
      (eqIf (readChild .formula w (one first wp) t) (constant 1)
        (eqIf (readChild .forms w (one second wp) t) (constant 1) (constant 1) .zero) .zero)
  | .sequent => gates w t w [.child .forms,.child .forms]
  | .numeral | .term | .formula | .proof =>
    chooseZero w .zero (dispatch w t (one first wp) (one second wp) (clauses kind))

def step : PR 2 :=
  let w := PR.proj 0
  let t := PR.proj 1
  [Kind.numeral,Kind.term,Kind.formula,Kind.forms,Kind.sequent,Kind.proof].foldr
    (fun k r => pushPR (checkAt w t k) r) .zero

def parsePR (k : Kind) : PR 1 := field (one (appendPR step) (.proj 0)) k.index

def earlierSlot (kind : Kind) (w x t : Nat) : Nat :=
  inspectWord (inspectWord t (w-(x+1))) kind.index

def allSlots (w t z : Nat) : Nat → List Slot → Bool
  | _,[] => true
  | i,.scalar::rest => allSlots w t z (i+1) rest
  | i,.paCode::rest => (inspectWord z i < 6) && allSlots w t z (i+1) rest
  | i,.child k::rest =>
    (earlierSlot k w (inspectWord z i) t == 1) && allSlots w t z (i+1) rest

theorem gateSlots_run {n : Nat} (here tab payload : PR n) (g : Fin n → Nat)
    (i : Nat) (slots : List Slot) (yes : PR n) :
    (gateSlots here tab payload i slots yes).eval g =
      if allSlots (here.eval g) (tab.eval g) (payload.eval g) i slots
      then yes.eval g else 0 := by
  induction slots generalizing i with
  | nil => rfl
  | cons h tail ih =>
    cases h with
    | scalar => exact ih (i+1)
    | paCode =>
      simp only [gateSlots,Aperture.Code.runLt,fieldRun,constantExact,ih,allSlots,Aperture.Bridge.PR.eval]
      by_cases p : inspectWord (payload.eval g) i < 6 <;> simp [p]
    | child k =>
      simp only [gateSlots,Aperture.Code.runEq,fieldRun,readChild,priorEval,constantExact,ih,
        allSlots,earlierSlot,Aperture.Bridge.PR.eval]
      by_cases p : inspectWord (inspectWord (tab.eval g)
        (here.eval g-(inspectWord (payload.eval g) i+1))) k.index = 1 <;> simp [p]

theorem parse_run (k : Kind) (w : Nat) :
    unary (parsePR k) w = inspectWord (unary (appendPR step) w) k.index := by
  unfold unary parsePR
  rw [fieldRun,Aperture.Code.runOne]
  rfl


def pick (tag : Nat) : List Rule → Option (List Slot)
  | [] => none
  | (c,ss)::rest => if tag = c then some ss else pick tag rest

theorem gates_run {n : Nat} (here tab payload : PR n) (g : Fin n → Nat)
    (xs : List Nat) (h : payload.eval g = vec xs) (ss : List Slot) :
    (gates here tab payload ss).eval g =
      if xs.length = ss.length ∧ allSlots (here.eval g) (tab.eval g) (vec xs) 0 ss
      then 1 else 0 := by
  unfold gates
  rw [Aperture.Code.runEq,Aperture.Code.runOne,constantExact,gateSlots_run,constantExact,h,lenExact]
  by_cases e : xs.length = ss.length <;> simp [e,Aperture.Bridge.PR.eval]

theorem dispatch_run {n : Nat} (here tab tag payload : PR n) (g : Fin n → Nat)
    (xs : List Nat) (h : payload.eval g = vec xs) (rules : List Rule) :
    (dispatch here tab tag payload rules).eval g =
      match pick (tag.eval g) rules with
      | none => 0
      | some ss => if xs.length = ss.length ∧
          allSlots (here.eval g) (tab.eval g) (vec xs) 0 ss then 1 else 0 := by
  induction rules with
  | nil => rfl
  | cons hc tail ih =>
    rcases hc with ⟨c,ss⟩
    simp only [dispatch,Aperture.Code.runEq,constantExact,gates_run here tab payload g xs h ss,ih,pick]
    by_cases e : tag.eval g = c <;> simp [e]

theorem step_item (w t : Nat) (k : Kind) :
    inspectWord (test step w t) k.index =
      (checkAt (PR.proj 0) (PR.proj 1) k : PR 2).eval
        (Aperture.Bridge.cons w (Aperture.Bridge.cons t Fin.elim0)) := by
  let g : Fin 2 → Nat := Aperture.Bridge.cons w (Aperture.Bridge.cons t Fin.elim0)
  let f (kind : Kind) := (checkAt (PR.proj 0) (PR.proj 1) kind : PR 2).eval g
  have e : test step w t = vec [f .numeral,f .term,f .formula,f .forms,f .sequent,f .proof] := by
    unfold test step
    simp only [List.foldr_cons,List.foldr_nil,runPush,Aperture.Bridge.PR.eval,f,g,vec]
  rw [e,inspectVec]
  cases k <;> rfl

#print axioms gates_run
#print axioms dispatch_run
#print axioms step_item

#print axioms gateSlots_run
#print axioms parse_run
end StockSponsorSourceWordCheck
