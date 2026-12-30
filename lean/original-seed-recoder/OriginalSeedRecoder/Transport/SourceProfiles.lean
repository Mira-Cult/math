import OriginalSeedRecoder.Transport.SourceEmit
import OriginalSeedRecoder.Transport.OmegaMem

/-! The numerical scanner stores pairs (logical height, stability term).
    Both components are determined by the formula skeleton, including
    the *sort* of each quantifier and predicate argument. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open View (eH mH qH)

def ident : M := bindN (varN Z)
def stabR : M := bindN (feedN (varN Z) ident)
def stabNeg : M := bindN (bindN (feedN (varN O) (bindN (feedN (varN Z) (varN O)))))
def stabArr (x : M) := bindN (bindN (feedN x
  (bindN (feedN (varN (lit 2)) (bindN (feedN (varN O) (feedN (varN Z) (varN (lit 2)))))))))
def stabPoly (x : M) := bindN (bindN (feedN x
  (bindN (feedN (varN O) (bindN (feedN (varN O) (replayN (varN Z))))))))
def stabAll (s x : M) := cond s (stabArr x) (stabPoly x)
def stabEq (s : M) := cond s stabNeg (stabAll (P s) stabNeg)
def stabMem (s : M) := cond s stabNeg (stabPoly (stabArr stabNeg))

def dbot : M := pairN Z stabR
def deq (s : M) := pairN (eH s) (stabEq s)
def dmem (s : M) := pairN (mH s) (stabMem s)
def dneg (x : M) := pairN (S (F x)) stabNeg
def dimp (x y : M) := pairN (S (supN (F x) (F y))) (stabArr (G y))
def dand (x y : M) := pairN (S (S (supN (F x) (S (F y))))) stabNeg
def dor (x y : M) := pairN (S (supN (S (F x)) (S (S (F y))))) (stabArr stabNeg)
def dall (s x : M) := pairN (qH s (F x)) (stabAll s (G x))
def dex (s x : M) := pairN (S (qH s (S (F x)))) stabNeg

theorem seven (s : M) : quadruple s ⊕ₚ (s ⊕ₚ s ⊕ₚ s) = prodN (lit 7) s := by
  refine Model.induction
    (fun j : M => quadruple j ⊕ₚ (j ⊕ₚ j ⊕ₚ j) = prodN (lit 7) j)
    (by unfold quadruple prodN;pra_matrix) ?_ ?_ s
  · simp only [quadruple,addZ,prodZero]
  · intro j h
    rw [prodSucc,← h]
    simp only [quadruple,addSucc,addS,lit,addZ]

variable (s x y : E) (r : Fin 1 → M)

@[pra_eval] theorem rankE : eval (rank7 s) r = prodN (lit 7) (eval s r) := by
  simp only [rank7,pra_eval,seven]
@[pra_eval] theorem eqDepthE : eval (eqDepth s) r = eH (eval s r) := by
  simp only [eqDepth,eH,pra_eval]
@[pra_eval] theorem memDepthE : eval (memDepth s) r = mH (eval s r) := by
  simp only [memDepth,mH,pra_eval,lit,addS,addZ]
@[pra_eval] theorem qDepthE :
    eval (qDepth s x) r = qH (eval s r) (eval x r) := by
  simp only [qDepth,qH,pra_eval]
  by_cases h : eval s r = Z
  · rw [h,condZ,condZ];rfl
  · rw [condNZ h,condNZ h]

@[pra_eval] theorem identE : eval idP r = ident := by
  simp only [idP,ident,pra_eval];rfl
@[pra_eval] theorem srE : eval sR r = stabR := by
  simp only [sR,stabR,pra_eval];rfl
@[pra_eval] theorem snE : eval sNeg r = stabNeg := by
  simp only [sNeg,stabNeg,pra_eval];rfl
@[pra_eval] theorem saE : eval (sArr x) r = stabArr (eval x r) := by
  simp only [sArr,stabArr,pra_eval];rfl
@[pra_eval] theorem spE : eval (sPoly x) r = stabPoly (eval x r) := by
  simp only [sPoly,stabPoly,pra_eval];rfl
@[pra_eval] theorem sallE : eval (sAll s x) r = stabAll (eval s r) (eval x r) := by
  simp only [sAll,stabAll,pra_eval]
@[pra_eval] theorem seqE : eval (sEq s) r = stabEq (eval s r) := by
  simp only [sEq,stabEq,pra_eval]
@[pra_eval] theorem smemE : eval (sMem s) r = stabMem (eval s r) := by
  simp only [sMem,stabMem,pra_eval]

@[pra_eval] theorem dbotE :
    eval (botD ) r = dbot  := by
  simp only [botD,dbot,pra_eval] <;> rfl
@[pra_eval] theorem deqE :
    eval (eqD s) r = deq (eval s r) := by
  simp only [eqD,deq,pra_eval] <;> rfl
@[pra_eval] theorem dmemE :
    eval (memD s) r = dmem (eval s r) := by
  simp only [memD,dmem,pra_eval] <;> rfl
@[pra_eval] theorem dnegE :
    eval (negD x) r = dneg (eval x r) := by
  simp only [negD,dneg,pra_eval] <;> rfl
@[pra_eval] theorem dimpE :
    eval (impD x y) r = dimp (eval x r) (eval y r) := by
  simp only [impD,dimp,pra_eval] <;> rfl
@[pra_eval] theorem dandE :
    eval (andD x y) r = dand (eval x r) (eval y r) := by
  simp only [andD,dand,pra_eval] <;> rfl
@[pra_eval] theorem dorE :
    eval (orD x y) r = dor (eval x r) (eval y r) := by
  simp only [orD,dor,pra_eval] <;> rfl
@[pra_eval] theorem dallE :
    eval (allD s x) r = dall (eval s r) (eval x r) := by
  simp only [allD,dall,pra_eval] <;> rfl
@[pra_eval] theorem dexE :
    eval (exD s x) r = dex (eval s r) (eval x r) := by
  simp only [exD,dex,pra_eval] <;> rfl
#print axioms seven
#print axioms dexE
end Aperture.PRA.Finite.Expr.Plain
