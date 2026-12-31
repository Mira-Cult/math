import ParameterFreeReadersCoding.PRGraphRecursion

namespace ParameterFreeReaders.Buchholz.ID.PRSource
open Aperture.Bridge

/-- Functional graph as a finite true arithmetic disjunction, usable
with the actual existential totality derivation. -/
def graphFunctional {B truth n} (parity : GraphParity truth) (eqSymbol : Nat)
    (hEq : ∀ x y, truth eqSymbol [x,y]=true ↔ x=y)
    (p : PR n) (xs : List NTerm) (hxs : xs.length=n) (y z : NTerm) :
    StandardProof B truth [.arith eqSymbol [y,z] true,
      (graphAtom p xs y).neg,(graphAtom p xs z).neg] :=
  .arithmeticClause _ (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> trivial)
    (by
      intro env
      cases hy : truth (graphSymbol p) (y.eval env::xs.map (NTerm.eval env))
      · exact ⟨graphSymbol p,y::xs,false,by simp [graphAtom,Formula.neg],hy⟩
      · cases hz : truth (graphSymbol p) (z.eval env::xs.map (NTerm.eval env))
        · exact ⟨graphSymbol p,z::xs,false,by simp [graphAtom,Formula.neg],hz⟩
        · refine ⟨eqSymbol,[y,z],true,by simp,?_⟩
          apply (hEq _ _).mpr
          exact ((parity p _ _ (by simpa using hxs)).mp hy).trans
            ((parity p _ _ (by simpa using hxs)).mp hz).symm)

/-- Transport the output of a PR graph across a proved numerical
identity between actual program evaluations. Hypothesis is an
equational fact (e.g. decode(encode(x,y))=x), not graph totality. -/
def graphEquation {B truth n m} (parity : GraphParity truth)
    (p : PR n) (q : PR m) (xs zs : List NTerm)
    (hxs : xs.length=n) (hzs : zs.length=m) (y : NTerm)
    (eqn : ∀ env,p.eval (valuation xs env n)=q.eval (valuation zs env m)) :
    StandardProof B truth [graphAtom q zs y,(graphAtom p xs y).neg] :=
  .arithmeticClause _ (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> trivial)
    (by
      intro env
      cases h : truth (graphSymbol p) (y.eval env::xs.map (NTerm.eval env))
      · exact ⟨graphSymbol p,y::xs,false,by simp [graphAtom,Formula.neg],h⟩
      · refine ⟨graphSymbol q,y::zs,true,by simp [graphAtom],?_⟩
        apply (parity q _ _ (by simpa using hzs)).mpr
        exact ((parity p _ _ (by simpa using hxs)).mp h).trans (eqn env))

/-- Reserve zero and all odd symbols for independent arithmetic
predicates. Positive even symbols are the literal PR graphs. -/
def combinedTruth (extra : Nat → List Nat → Bool) (s : Nat) (args : List Nat) : Bool :=
  if s=0 ∨ s%2=1 then extra s args else graphTruth s args

theorem combinedGraphParity (extra : Nat → List Nat → Bool) : GraphParity (combinedTruth extra) := by
  intro n p y xs hn
  rw [combinedTruth,ite_eq_right (show ¬(graphSymbol p=0 ∨ graphSymbol p%2=1) by
    unfold graphSymbol
    omega)]
  exact graphTruthExact p y xs hn

theorem combinedZero (extra : Nat → List Nat → Bool) (xs : List Nat) :
    combinedTruth extra 0 xs=extra 0 xs := rfl

theorem combinedOdd (extra : Nat → List Nat → Bool) (s : Nat) (xs : List Nat) :
    combinedTruth extra (2*s+1) xs=extra (2*s+1) xs := by
  rw [combinedTruth,ite_eq_left (Or.inr (by omega))]

def historyGraphTruth (R : List Nat → Bool) (s : Nat) (args : List Nat) : Bool :=
  combinedTruth (fun _=>R) s args

theorem historyGraphParity (R : List Nat → Bool) : GraphParity (historyGraphTruth R) :=
  combinedGraphParity _

theorem historyGraphZero (R : List Nat → Bool) (xs : List Nat) :
    historyGraphTruth R 0 xs=R xs := rfl

/-- A nontrivial concrete recursion/composition proof, with a free
parameter and a numeral specialization. -/
def addProgram : PR 2 := .recN (.proj 0) (.comp .succ (fun _=>.proj 0))

def addGraphProof (B : Bank) : StandardProof B graphTruth
    [total addProgram [.var 0,.num 7]] :=
  prGraphTotal graphTruthParity addProgram _ rfl

theorem addProgramExample : addProgram.eval (cons 5 (cons 7 Fin.elim0))=12 := by decide

#print axioms addGraphProof
#print axioms addProgramExample

#print axioms graphFunctional
#print axioms graphEquation
#print axioms combinedGraphParity
#print axioms combinedOdd
#print axioms historyGraphParity

end ParameterFreeReaders.Buchholz.ID.PRSource
