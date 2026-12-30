import FiniteOrderCollapsing.Examples.Worked.Demo3Builder
import FiniteOrderCollapsing.Lazy.GeneralProof

namespace LeastClassDemo
open Z3Source Demo3Builder
open FlatBH.GeneralProof

/-- A literal real code for a rule: even bits describe its conclusion;
    odd bits describe a sequence of premises via quadratic pairing. -/
def pairCode (i n : N) : N :=
  plus (times (plus i n) (plus i n)) i

def head (r y : R) : F :=
  allN fun n => iffF (mem n y) (mem (plus n n) r)
def need (r x : R) : F :=
  someN fun i => allN fun n =>
    iffF (mem n x) (mem (s (plus (pairCode i n) (pairCode i n))) r)

/-- Closure under every rule in G, with every decoded premise paid. -/
def closedUnder (G B : C) : F :=
  allR fun r => thenF (memC r G)
    (thenF (allR fun x => thenF (need r x) (memC x B))
      (allR fun y => thenF (head r y) (memC y B)))

/-- Impredicative definition of the least closure. -/
def leastPred (G : C) (x : R) : F :=
  allC fun B => thenF (closedUnder G B) (memC x B)
def leastOf (G L : C) : F :=
  allC fun B => thenF (closedUnder G B)
    (allR fun x => thenF (memC x L) (memC x B))
def isLeast (G L : C) : F := both (closedUnder G L) (leastOf G L)

def proofBuilder : D :=
  classI fun G =>
    collectC (leastPred G) fun L spec =>
      exIC (isLeast G) L (pair
        (realI fun r => given (memC r G) fun hr =>
          given (allR fun x => thenF (need r x) (memC x L)) fun hneeds =>
            realI fun y => given (head r y) fun hy =>
              mp (snd (atR spec y))
                (classI fun B => given (closedUnder G B) fun hB =>
                  let rb := mp (atR hB r) hr
                  let allB := realI fun x => given (need r x) fun hx =>
                    let lx := mp (atR hneeds x) hx
                    let pb := mp (fst (atR spec x)) lx
                    mp (atC pb B) hB
                  mp (atR (mp rb allB) y) hy))
        (classI fun B => given (closedUnder G B) fun hB =>
          realI fun x => given (memC x L) fun hx =>
            mp (atC (mp (fst (atR spec x)) hx) B) hB))

def proof : Pf := Demo3Builder.closed proofBuilder
def statement : Fm := (allC fun G => someC (isLeast G)) ⟨0,0,0,[]⟩

#eval (infer (Ctx.empty 3) proof == some ⟨[],[statement]⟩)
#eval infer (Ctx.empty 2) proof == none
theorem z3Checked : infer (Ctx.empty 3) proof = some ⟨[],[statement]⟩ := by decide +kernel
theorem z2Rejected : infer (Ctx.empty 2) proof = none := by decide +kernel

def input : Input 3 := ⟨statement,proof,z3Checked⟩
theorem acceptedBound : lazyBound? 3 proof statement = some (lazyBound input) := lazyBoundAccepted input
theorem boundLegal : ordinalValid 1 (lazyBound input) = true := lazyBoundLegal input

#print axioms z3Checked
#print axioms z2Rejected
#print axioms acceptedBound
#print axioms boundLegal

open FiniteTrace
/-- The initial machine step exists because a closed source term
    cannot be a free numerical variable. No proof search or choice. -/
theorem startMoves (reply : Nat) :
    ∃ t, LazyMajorant.sourceStep reply (LazyMajorant.Shadow.start (sourceProgram input)) = some t := by
  cases h : sourceProgram input with
  | var i =>
    have hw := sourceClosed input
    rw [h] at hw
    simp [StructuralMajorant.emit,StructuralMajorant.width] at hw
  | lam e => simp [LazyMajorant.Shadow.start,LazyMajorant.sourceStep]
  | app f x => simp [LazyMajorant.Shadow.start,LazyMajorant.sourceStep]
  | draw => simp [LazyMajorant.Shadow.start,LazyMajorant.sourceStep]

/-- A checked actual original-machine transition and a genuine
    strict decrease of the literal two-constructor ordinal syntax. -/
theorem firstStrict (reply : Nat) :
    ∃ t a b,
      LazyMajorant.sourceStep reply (LazyMajorant.Shadow.start (sourceProgram input))=some t ∧
      lazyMark input t=some a ∧
      lazyMark input (LazyMajorant.Shadow.start (sourceProgram input))=some b ∧
      ordinalValid 1 a=true ∧ ordinalValid 1 b=true ∧
      ordinalCompare a b=.lt ∧ ordinalCompare b (lazyBound input)=.lt := by
  obtain ⟨t,h⟩ := startMoves reply
  obtain ⟨a,b,ha,hb,hva,hvb,hlt,hbound⟩ :=
    literalDescent input (.start) h
  exact ⟨t,a,b,h,ha,hb,hva,hvb,hlt,hbound⟩

#print axioms firstStrict
end LeastClassDemo

