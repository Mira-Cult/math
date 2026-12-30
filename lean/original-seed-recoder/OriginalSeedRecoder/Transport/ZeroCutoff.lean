import OriginalSeedRecoder.Transport.ZeroVisit

/-! A single-slot substitution and a cutoff shift on printed labels.
The environment is ⟨cutoff, argument⟩. A binder increments the cutoff
without traversing the argument. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (eqv eqvE eqvHit eqvMiss less lessE small large)
variable {M : Type} [Ops M] [Model M]

def advance (t i : M) := eqv (F t) O (S i) i

theorem bumpAtPair (t i z : M) : bump t (pairN i z) = pairN (advance t i) z := by
  unfold bump advance
  rw [fstPair,sndPair]
  by_cases e : F t = O
  · rw [eqvHit _ _ e,eqvHit _ _ e]
  · rw [eqvMiss _ _ e,eqvMiss _ _ e]

theorem adv_le {i j : M} (t : M) (e : i ≤ₚ j) : advance t i ≤ₚ advance t j := by
  unfold advance
  by_cases a : F t = O
  · rw [eqvHit _ _ a,eqvHit _ _ a];exact leSucc e
  · rw [eqvMiss _ _ a,eqvMiss _ _ a];exact e

theorem adv_add (t i j : M) : advance t (i ⊕ₚ j) = advance t i ⊕ₚ j := by
  unfold advance
  by_cases a : F t = O
  · rw [eqvHit _ _ a,eqvHit _ _ a,addSucc]
  · rw [eqvMiss _ _ a,eqvMiss _ _ a]

theorem adv_suc (t i : M) : advance t (S i) = S (advance t i) := by
  unfold advance
  by_cases a : F t = O
  · rw [eqvHit _ _ a,eqvHit _ _ a]
  · rw [eqvMiss _ _ a,eqvMiss _ _ a]

def cutoff (i k a : M) := less i k i (i ⊕ₚ a)
def raiseVar : PR 1 :=
  let x := (.proj 0 : PR 1)
  let i := leftP x
  let k := leftP (rightP x)
  let n := rightP (rightP x)
  variableP (ltIf i k i (add i n))

theorem raiseVarE (i k a : M) :
    at1 raiseVar (pairN i (pairN k a)) = variableN (cutoff i k a) := by
  simp only [at1,raiseVar,variableE,lessE,pra_eval,push,Fin.cases_zero];rfl

namespace Printer
variable (p : Printer)

def shift (x k a : M) := p.act raiseVar x (pairN k a)
def plugVar : PR 1 :=
  let x := (.proj 0 : PR 1)
  let i := leftP x
  let k := leftP (rightP x)
  let n := rightP (rightP x)
  ltIf i k (variableP i)
    (eqIf i k (two (p.action raiseVar).term n (pair .zero k)) (variableP (one pred i)))
def plug (x k a : M) := p.act p.plugVar x (pairN k a)
def replace (i k a : M) :=
  less i k (variableN i) (eqv i k (p.shift a Z k) (variableN (P i)))

theorem plugVarE (i k a : M) :
    at1 p.plugVar (pairN i (pairN k a)) = p.replace i k a := by
  simp only [at1,plugVar,variableE,lessE,eqvE,pra_eval,push,Fin.cases_zero];rfl

theorem shiftZ (k a : M) : p.shift Z k a = Z := p.actZ _ _
theorem plugZ (k a : M) : p.plug Z k a = Z := p.actZ _ _

theorem shiftAt {t : M} (v : F t = Z) (x y k a : M) :
    p.shift (tree t x y) k a = variableN (cutoff (G t) k a) := by
  rw [shift,actTree,v,condZ,raiseVarE]

theorem plugAt {t : M} (v : F t = Z) (x y k a : M) :
    p.plug (tree t x y) k a = p.replace (G t) k a := by
  rw [plug,actTree,v,condZ,plugVarE]

theorem shiftVar (i k a : M) : p.shift (variableN i) k a = variableN (cutoff i k a) := by
  rw [shift,actVar,raiseVarE]
theorem plugV (i k a : M) : p.plug (variableN i) k a = p.replace i k a := by
  rw [plug,actVar,plugVarE]

theorem shiftNode {t : M} (h : F t ≠ Z) (x y k a : M) :
    p.shift (tree t x y) k a =
      p.smart t (p.shift x (advance t k) a) (p.shift y (advance t k) a) := by
  rw [shift,actNode p _ h,bumpAtPair];rfl

theorem plugNode {t : M} (h : F t ≠ Z) (x y k a : M) :
    p.plug (tree t x y) k a =
      p.smart t (p.plug x (advance t k) a) (p.plug y (advance t k) a) := by
  rw [plug,actNode p _ h,bumpAtPair];rfl

theorem shiftSmart {t : M} (h : F t ≠ Z) (x y k a : M) :
    p.shift (p.smart t x y) k a =
      p.smart t (p.shift x (advance t k) a) (p.shift y (advance t k) a) := by
  rw [shift,actSmart p _ h,bumpAtPair];rfl

theorem plugSmart {t : M} (h : F t ≠ Z) (x y k a : M) :
    p.plug (p.smart t x y) k a =
      p.smart t (p.plug x (advance t k) a) (p.plug y (advance t k) a) := by
  rw [plug,actSmart p _ h,bumpAtPair];rfl

theorem shiftLow {i k : M} (h : i <ₚ k) (a : M) : cutoff i k a = i := small h _ _
theorem shiftHigh {i k : M} (h : k ≤ₚ i) (a : M) : cutoff i k a = i ⊕ₚ a := large h _ _
theorem substLow {i k : M} (h : i <ₚ k) (a : M) :
    p.replace i k a = variableN i := small h _ _
theorem substEq (i a : M) : p.replace i i a = p.shift a Z i := by
  rw [replace,large (leR _),eqvHit _ _ rfl]
theorem substHigh {i k : M} (h : k <ₚ i) (a : M) :
    p.replace i k a = variableN (P i) := by
  rw [replace,large (leTrans (leStep _) h),eqvMiss _ _ (Ne.symm (ltNe h))]

end Printer
end Aperture.PRA.Finite.Expr
