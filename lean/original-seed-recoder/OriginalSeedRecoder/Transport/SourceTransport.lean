import OriginalSeedRecoder.Transport.SourceWires

/-! The exact transport and comprehension programs. The fourth
    argument of congrN counts the occurrences crossed under binders;
    `l` is instead an absolute port level. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk

def frameN (v s i n f r l x : M) :=
  pairN v (pairN s (pairN i (pairN n (pairN f (pairN r (pairN l x))))))
def dirN (s j x : M) := feedN (stabArr (stabMem s))
  (bindN (feedN x (bindN (bindN (feedN (varN (lit 2)) (varN j))))))
def syN (s : M) := bindN (feedN (feedN (varN Z)
  (dirN s Z (varN (lit 2)))) (dirN s O (varN (lit 2))))
def symN (s x : M) := feedN (bindN (bindN
  (feedN (bindN (syN s)) (cond s (feedN (varN O) (varN Z)) (replayN (varN Z)))))) x
def delayN (s i x : M) := readN sinker (pairN s i) x
def congrN (v s x i n f r l y : M) :=
  result transport.walk (quadruple x) (pairN x (frameN v s i n f r l y))
def substN (v s x n l h i : M) :=
  let spec := feedN (G (descN x)) (bindN (feedN (useN (S l) h)
    (bindN (feedN (varN O) (useN (S (S l)) i)))))
  let k := delayN s Z x
  let w := congrN v (P s) x Z n l (S l) (S (S l)) (useN (S (S l) ⊕ₚ k) i)
  cond s spec (feedN (bindN (feedN (bindN w) (symN (P s) (varN Z)))) (useN l h))

def specNatN (x : M) := bindN (bindN
  (feedN (feedN (varN Z) (G (descN x))) (bindN (bindN (feedN (varN Z) (varN O))))))
def specSetN (v s x n l : M) :=
  let use := bindN (feedN (G (descN x)) (feedN
      (sealN (varN Z) (unboxWireN v s x)) (reflN s (S (S l)))))
  let make := bindN (bindN (bindN (bindN (feedN (varN Z)
      (substN v s x n (S (S (S (S l)))) (S (S l)) (S l))))))
  bindN (bindN (feedN (feedN (varN Z) use) make))
def specN (v s x n l : M) := cond s (specNatN x) (specSetN v s x n l)
def compreN (v s x n l : M) := bindN (feedN
  (sealN (varN Z) (noWire (specWireN v s x))) (specN v s x n (S l)))

variable (v s i n f r l x y h : E) (u : Fin 1 → M)
@[pra_eval] theorem evdirP (b : Bool) :
    eval (Walk.dirP s b x) u = dirN (eval s u) (if b then O else Z) (eval x u) := by
  cases b <;> simp only [Walk.dirP,dirN,pra_eval] <;> rfl
@[pra_eval] theorem evframeP :
    eval (Walk.frameP v s i n f r l x) u = frameN (eval v u) (eval s u) (eval i u) (eval n u) (eval f u) (eval r u) (eval l u) (eval x u) := by
  simp only [Walk.frameP,frameN,pra_eval] <;> rfl
@[pra_eval] theorem evsyEnd :
    eval (Walk.syEnd s) u = syN (eval s u) := by
  simp only [Walk.syEnd,syN,pra_eval] <;> rfl
@[pra_eval] theorem evsymP :
    eval (Walk.symP s x) u = symN (eval s u) (eval x u) := by
  simp only [Walk.symP,symN,pra_eval] <;> rfl
@[pra_eval] theorem evdelay :
    eval (Walk.delay s i x) u = delayN (eval s u) (eval i u) (eval x u) := by
  simp only [Walk.delay,delayN,pra_eval] <;> rfl
@[pra_eval] theorem evcongrP :
    eval (Walk.congrP v s x i n f r l y) u = congrN (eval v u) (eval s u) (eval x u) (eval i u) (eval n u) (eval f u) (eval r u) (eval l u) (eval y u) := by
  simp only [Walk.congrP,congrN,pra_eval] <;> rfl
@[pra_eval] theorem evsubstP :
    eval (Walk.substP v s x n l h i) u = substN (eval v u) (eval s u) (eval x u) (eval n u) (eval l u) (eval h u) (eval i u) := by
  simp only [Walk.substP,substN,plus2,pra_eval] <;> rfl
@[pra_eval] theorem evspecNat :
    eval (Walk.specNat x) u = specNatN (eval x u) := by
  simp only [Walk.specNat,specNatN,pra_eval] <;> rfl
@[pra_eval] theorem evspecSet :
    eval (Walk.specSet v s x n l) u = specSetN (eval v u) (eval s u) (eval x u) (eval n u) (eval l u) := by
  simp only [Walk.specSet,specSetN,plus2,plus3,pra_eval] <;> rfl
@[pra_eval] theorem evspecP :
    eval (Walk.specP v s x n l) u = specN (eval v u) (eval s u) (eval x u) (eval n u) (eval l u) := by
  simp only [Walk.specP,specN,pra_eval] <;> rfl
@[pra_eval] theorem evcompreP :
    eval (Walk.compreP v s x n l) u = compreN (eval v u) (eval s u) (eval x u) (eval n u) (eval l u) := by
  simp only [Walk.compreP,compreN,pra_eval] <;> rfl

#print axioms evcongrP
#print axioms evcompreP
end Aperture.PRA.Finite.Expr.Plain
