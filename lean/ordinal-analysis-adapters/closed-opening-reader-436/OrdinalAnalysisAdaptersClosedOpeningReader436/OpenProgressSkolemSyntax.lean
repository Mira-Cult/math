import ParameterFreeReaders.BuchholzIDPrenex
import ParameterFreeReadersCoding.EnvEvalOracleQuantifiers
import ParameterFreeReadersCoding.PackedWordAlgebra
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.Code
open PRSource
open ND (pathLookupPR pathExtendPR envTermPR envEvalOracle envEval)
open ParameterFreeReaders.PackedWords (lengthPR)

def conjunctionPR {n : Nat} : List (PR n)→PR n
  | []=>inc .zero
  | a::as=>chooseZero a .zero (conjunctionPR as)
def eqPR {n : Nat} (a b : PR n) : PR n := eqIf a b (inc .zero) .zero
def lessPR {n : Nat} (a b : PR n) : PR n := ltIf a b (inc .zero) .zero
def len {n : Nat} (a : PR n) : PR n := one lengthPR a
def lookup {n : Nat} (a j : PR n) : PR n := two pathLookupPR a j
def push {n : Nat} (a g : PR n) : PR n := inc (pair a g)
def appendOne {n : Nat} (g a : PR n) : PR n := two pathExtendPR g a

/-- At each prefix step the universal tuple index, and the code of
its already seen prefix, are fixed finite PR computations. Existential
address j+1 depends on that prefix only, never on later inputs. -/
structure AssignmentPlan where
  position : Nat
  universals : Nat
  uPrefix : PR 3
  env : PR 3
  addresses : List (PR 3)

def initialPlan : AssignmentPlan := ⟨0,0,.zero,push (.proj 2) .zero,[]⟩
def assignmentStep (q : Bool) (a : AssignmentPlan) : AssignmentPlan :=
  if q then
    let v := lookup (.proj 1) (constant a.universals)
    ⟨a.position+1,a.universals+1,appendOne a.uPrefix v,push v a.env,a.addresses⟩
  else
    let addr := pair (constant (a.position+1)) a.uPrefix
    let v := lookup (.proj 0) addr
    ⟨a.position+1,a.universals,a.uPrefix,push v a.env,a.addresses++[addr]⟩

def assignment (qs : List Bool) : AssignmentPlan :=
  qs.foldl (fun a q=>assignmentStep q a) initialPlan

def oracleTerms (i : Nat) : Formula→List NTerm
  | .arith .. => []
  | .row j t _ => if j=i then [t] else []
  | .conj a b | .disj a b => oracleTerms i a++oracleTerms i b
  | .all _ | .ex _ => [] -- the actual matrix is quantifier-free

def bitAddr {n : Nat} (t : PR n) : PR n := pair .zero t
def bitLookupPR : PR 2 := lookup (.proj 0) (bitAddr (.proj 1))

/-- A matrix test is due only when the entire required finite assignment
is present. The index of a Y bit is a PR expression in that assignment. -/
def readyPR (i : Nat) (p : Prenex.Form) : PR 3 :=
  let a := assignment p.quantifiers
  let bound := len (.proj 0)
  conjunctionPR
    ([lessPR (.proj 1) bound,eqPR (len (.proj 1)) (constant a.universals)] ++
      a.addresses.map (fun j=>lessPR j bound) ++
      (oracleTerms i p.matrix).map (fun t=>lessPR (bitAddr (one (envTermPR t) a.env)) bound))

/-- Argument order (candidate bit index, packed prefix). -/
def bitDuePR : PR 2 :=
  conjunctionPR [lessPR (.proj 0) (len (.proj 1)),
    eqPR (one first (.proj 0)) .zero]

/-- Word predicate: free slot 0 is the packed partial assignment,
free slot 1 is the fixed numerical parameter of the test. -/
def validWord (i : Nat) (p : Prenex.Form) : Formula :=
  let bits := Formula.all (.disj (graphAtom bitDuePR [.var 0,.var 1] (.num 1)).neg
    (.disj (graphAtom pathLookupPR [.var 1,.var 0] (.num 0))
           (graphAtom pathLookupPR [.var 1,.var 0] (.num 1))))
  let oracleBit := graphAtom bitLookupPR [.var 3,.var 0] (.num 1)
  let checkedMatrix := Formula.ex
    (.conj (graphBody (assignment p.quantifiers).env [.var 1,.var 0,.var 2])
      (envEvalOracle p.matrix i oracleBit (.var 0)))
  let tests := Formula.all (.disj
    (graphAtom (readyPR i p) [.var 1,.var 0,.var 2] (.num 1)).neg checkedMatrix)
  .conj bits tests

def node {n : Nat} (tag parameter word : PR n) : PR n :=
  pair tag (pair parameter word)
def nodeTag {n : Nat} (v : PR n) : PR n := one first v
def nodeParameter {n : Nat} (v : PR n) : PR n := one first (one second v)
def nodeWord {n : Nat} (v : PR n) : PR n := one second (one second v)
def rootPR (k : Nat) : PR 1 := node (constant k) (.proj 0) .zero

def nodeEnvPR : PR 1 :=
  push (nodeWord (.proj 0)) (push (nodeParameter (.proj 0)) .zero)

def nodeValid (i : Nat) (p : Prenex.Form) : Formula :=
  .ex (.conj (graphBody nodeEnvPR [.var 0]) (envEval (validWord i p) (.var 0)))

/-- Exact code shape of one-entry extension, preserving both the
external tag and the parameter fields. Argument 0 is the child. -/
def childShapePR (k : Nat) : PR 2 :=
  let c : PR 2 := .proj 0
  let p : PR 2 := .proj 1
  let cw := nodeWord c
  let pw := nodeWord p
  conjunctionPR [eqPR (nodeTag c) (constant k),eqPR (nodeTag p) (constant k),
    eqPR (nodeParameter c) (nodeParameter p),
    eqPR cw (appendOne pw (lookup cw (len pw)))]

def treeChild (oracle k : Nat) (p : Prenex.Form) : Formula :=
  .conj (graphAtom (childShapePR k) [.var 0,.var 1] (.num 1))
    (.conj ((nodeValid oracle p).at (.var 0)) ((nodeValid oracle p).at (.var 1)))

def bankChild (oracle : Nat) : List Formula→Nat→Formula
  | [],_ => .conj (.arith 0 [] true) (.arith 0 [] false)
  | θ::ts,k => .disj (treeChild oracle k (Prenex.convert θ.neg)) (bankChild oracle ts (k+1))

def operator (i oracle : Nat) (tests : List Formula) : Formula :=
  .all (.disj (bankChild oracle tests 1).neg (.row i (.var 0) true))

end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
