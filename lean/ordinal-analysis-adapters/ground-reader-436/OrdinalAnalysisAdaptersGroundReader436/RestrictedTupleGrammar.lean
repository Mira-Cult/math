import OrdinalAnalysisAdaptersGroundReader436.RestrictedAllTupleRanks
import ArithmeticCoding.PRStructuralCode
/-! An executable, exact recognizer for the actual tuple predicate
grammar, with no proof enumeration or supplied dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace Ground.Tuple
open Aperture.Bridge Aperture.Code
open OrdinalAnalysis
open Ordinal
open scoped Ordinal

private theorem nodesTwo {n : Nat} (p : PR 2) (x y : PR n) :
    (two p x y).nodes = p.nodes+(x.nodes+y.nodes+0)+1 := rfl
private theorem nodesChoose {n : Nat} (x y z : PR n) :
    (chooseZero x y z).nodes =
      (PR.recN (.proj (0 : Fin 2)) (.proj 3)).nodes+(x.nodes+(y.nodes+z.nodes+0))+1 := rfl
theorem nodesLexLt (p : PR 2) : p.nodes<(lex p).nodes := by
  unfold lex ltIf eqIf
  rw [nodesChoose,nodesChoose,nodesTwo]
  omega
theorem dimensionBound (n : Nat) : n < (predicate n).nodes := by
  induction n with
  | zero=>decide
  | succ n ih=>
    have a:=nodesLexLt (predicate n)
    change (predicate n).nodes<(predicate (n+1)).nodes at a
    omega
theorem nodesPredicateStrict : StrictMono (fun n=>(predicate n).nodes) :=
  strictMono_nat_of_lt_succ (fun n=>nodesLexLt (predicate n))
theorem predicateInj : Function.Injective predicate :=
  fun _a _b h=>nodesPredicateStrict.injective (congrArg PR.nodes h)

def parseTuple (p : PR 2) : Option Nat :=
  (List.range p.nodes).find? (fun n=>decide ((predicate n).shape=p.shape))

theorem parseTupleSound {p : PR 2} {n : Nat} (h : parseTuple p=some n) : p=predicate n :=
  by
  have e : decide ((predicate n).shape=p.shape)=true :=
    List.find?_some (p:=fun m=>decide ((predicate m).shape=p.shape)) h
  exact (PR.shapeInj (of_decide_eq_true e)).symm

theorem parseTupleExact (n : Nat) : parseTuple (predicate n)=some n := by
  cases e : parseTuple (predicate n) with
  | none =>
    have q := List.find?_eq_none.mp e n (List.mem_range.mpr (dimensionBound n))
    simp at q
  | some k =>
    have h:=parseTupleSound e
    rw [predicateInj h]

/-- Only the admitted tuple-production grammar is selected. Every
accepted certificate with its exact predicate in that grammar is handled. -/
def tupleAccepted (wkl : Bool) (p : Source.Input) : Prop :=
  Source.accepted wkl p ∧ ∃ n,p.1=predicate n

def compileTuple (wkl : Bool) (p : Source.Input) : Option Source.Program := do
  let n ← parseTuple p.1
  install wkl n p.2

theorem compileTupleExact (wkl : Bool) (p : Source.Input) :
    (compileTuple wkl p).isSome=true ↔ tupleAccepted wkl p := by
  cases e : parseTuple p.1 with
  | none =>
    have no : ¬∃ n,p.1=predicate n := by
      rintro ⟨n,h⟩
      rw [h,parseTupleExact] at e
      contradiction
    simp [compileTuple,e,tupleAccepted,no]
  | some n =>
    have hn:=parseTupleSound e
    have pair : p=(predicate n,p.2) := Prod.ext hn rfl
    simp [compileTuple,e,installExact,tupleAccepted,←pair,show ∃ m,p.1=predicate m from ⟨n,hn⟩]
theorem compileTupleSound (wkl : Bool) (p : Source.Input) (c : Source.Program)
    (h : compileTuple wkl p=some c) : Source.valid wkl p c := by
  cases e : parseTuple p.1 with
  | none=>simp [compileTuple,e] at h
  | some n=>
    have hn:=parseTupleSound e
    have pair : p=(predicate n,p.2) := Prod.ext hn rfl
    have installD : install wkl n p.2=some c := by simpa [compileTuple,e] using h
    rw [pair]
    exact installSound installD

def tupleCompiler (wkl : Bool) :
    CheckedCompiler Source.Input (fun _=>Source.Program) (tupleAccepted wkl) (Source.valid wkl) :=
  ⟨compileTuple wkl,compileTupleExact wkl,compileTupleSound wkl⟩

theorem actualCompilerCofinal (wkl : Bool) (a : Ordinal.{0}) (h : a<ω^ω) :
    ∃ n pf, Source.check wkl (predicate n,pf)=true ∧
      compileTuple wkl (predicate n,pf)=some (predicate n,reader n) ∧
      a<recordedRank n := by
  obtain ⟨n,pf,ok,inst,rank⟩:=actualInstalledCofinal wkl a h
  exact ⟨n,pf,ok,by simpa [compileTuple,parseTupleExact] using inst,rank⟩

#eval parseTuple (predicate 0)
#eval parseTuple (predicate 1)
#eval parseTuple (predicate 2)
#eval parseTuple (.zero : PR 2)
#print axioms parseTupleExact
#print axioms tupleCompiler
#print axioms actualCompilerCofinal
end Ground.Tuple
