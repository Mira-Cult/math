import OriginalSeedRecoder.Transport.ZeroMatrix
import OriginalSeedRecoder.Arithmetic.PRADigits

/-! Uniform first-order traversal of labels in a PRA model. A label
headed by 0 is a variable, by 1 is a binder and by 2 is a literal.
Other labels are rigid. The same smart constructors rebuild every
visit; only a pair of concrete number literals can be folded. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (eqv eqvE eqvHit eqvMiss)
variable {M : Type} [Ops M] [Model M]

def variableN (i : M) := tree (pairN Z i) Z Z
def number (i : M) := tree (pairN (S O) i) Z Z
def data (x : M) := G (head x)
def bump (t e : M) := eqv (F t) O (pairN (S (F e)) (G e)) e
def bumpAt (x e : M) := bump (head x) e

def variableP (i : PR 1) := consP (pair .zero i) (pair .zero .zero)
def numberP (i : PR 1) := consP (pair (constant 2) i) (pair .zero .zero)
def dataP (x : PR 1) := rightP (hd x)
def bumpP (t e : PR 1) := eqIf (leftP t) (constant 1) (pair (inc (leftP e)) (rightP e)) e

@[pra_eval] theorem variableE (i : PR 1) (a : Fin 1 → M) :
    eval (variableP i) a = variableN (eval i a) := by simp only [variableP,pra_eval];rfl
@[pra_eval] theorem numberE (i : PR 1) (a : Fin 1 → M) :
    eval (numberP i) a = number (eval i a) := by simp only [numberP,pra_eval];rfl
@[pra_eval] theorem dataE (i : PR 1) (a : Fin 1 → M) :
    eval (dataP i) a = data (eval i a) := by simp only [dataP,pra_eval];rfl
@[pra_eval] theorem bumpE (t e : PR 1) (a : Fin 1 → M) :
    eval (bumpP t e) a = bump (eval t a) (eval e a) := by simp only [bumpP,eqvE,pra_eval];rfl

@[pra_eval] theorem dataNumber (i : M) : data (number i) = i := by
  rw [data,number,tagTree,sndPair]

theorem bumpPair (t j e : M) :
    bump t (pairN j e) = cond ((F t ⊖ₚ O) ⊕ₚ (O ⊖ₚ F t))
      (pairN (S j) e) (pairN j e) := by
  rw [bump,fstPair,sndPair];rfl

/-- Return zero for no contraction; successor indicates the
literal result of arithmetic on the two closed arguments. -/
structure Printer where
  compute : PR 1

namespace Printer
variable (p : Printer)

def evalLit (t x y : M) := at1 p.compute (pairN t (pairN x y))
def smart (t x y : M) :=
  let c := p.evalLit t (data x) (data y)
  let q := tree t x y
  eqv x (number (data x)) (eqv y (number (data y)) (cond c q (number (P c))) q) q

def smartP (t x y : PR 1) :=
  let c := one p.compute (pair t (pair (dataP x) (dataP y)))
  let q := consP t (pair x y)
  eqIf x (numberP (dataP x)) (eqIf y (numberP (dataP y))
    (chooseZero c q (numberP (one pred c))) q) q

@[pra_eval] theorem smartE (t x y : PR 1) (a : Fin 1 → M) :
    eval (p.smartP t x y) a = p.smart (eval t a) (eval x a) (eval y a) := by
  simp only [smartP,eqvE,pra_eval];rfl

theorem smartNull (t : M) : p.smart t Z Z = tree t Z Z := by
  simp only [smart]
  rw [eqvMiss]
  exact fun h => treeNZ _ _ _ h.symm

def action (v : PR 1) : Recursor :=
  let z := (.proj 0 : PR 1)
  let up := bumpP (hd (leftP z)) (rightP z)
  let t := hd (leftP (leftP z))
  let e := rightP (leftP z)
  let l := leftP (rightP z)
  let r := rightP (rightP z)
  { base := .zero, leftEnv := up, rightEnv := up,
    join := chooseZero (leftP t) (one v (pair (rightP t) e)) (p.smartP t l r) }

def act (v : PR 1) (x e : M) := (p.action v).go x e

theorem actZ (v : PR 1) (e : M) : p.act v Z e = Z := by
  rw [act,Recursor.leaf];exact Equations.zero _

theorem actTree (v : PR 1) (t x y e : M) :
    p.act v (tree t x y) e = cond (F t) (at1 v (pairN (G t) e))
      (p.smart t (p.act v x (bump t e)) (p.act v y (bump t e))) := by
  unfold act
  rw [Recursor.fork]
  unfold action
  simp only [at1,pra_eval,push,Fin.cases_zero]

theorem actVar (v : PR 1) (i e : M) :
    p.act v (variableN i) e = at1 v (pairN i e) := by
  rw [variableN,actTree,fstPair,sndPair,condZ]

theorem actNum (v : PR 1) (i e : M) :
    p.act v (number i) e = number i := by
  rw [number,actTree,fstPair,condS,actZ,smartNull]

theorem actNode (v : PR 1) {t : M} (n : F t ≠ Z) (x y e : M) :
    p.act v (tree t x y) e =
      p.smart t (p.act v x (bump t e)) (p.act v y (bump t e)) := by
  rw [actTree,condNZ n]

theorem actSmart (v : PR 1) {t : M} (n : F t ≠ Z) (x y e : M) :
    p.act v (p.smart t x y) e =
      p.smart t (p.act v x (bump t e)) (p.act v y (bump t e)) := by
  by_cases a : x = number (data x)
  · by_cases b : y = number (data y)
    · have ax (d : M) : p.act v x d = x := (congrArg (fun u => p.act v u d) a).trans
        ((p.actNum ..).trans a.symm)
      have by' (d : M) : p.act v y d = y := (congrArg (fun u => p.act v u d) b).trans
        ((p.actNum ..).trans b.symm)
      rw [ax,by']
      simp only [smart,eqvHit _ _ a,eqvHit _ _ b]
      rcases casesZS (p.evalLit t (data x) (data y)) with z|⟨i,z⟩
      · rw [z,condZ,p.actNode v n,ax,by']
        simp only [smart,eqvHit _ _ a,eqvHit _ _ b,z,condZ]
      · rw [z,condS,actNum]
    · have h : p.smart t x y = tree t x y := by
        simp only [smart,eqvHit _ _ a,eqvMiss _ _ b]
      rw [h,actNode _ _ n]
  · have h : p.smart t x y = tree t x y := by simp only [smart,eqvMiss _ _ a]
    rw [h,actNode _ _ n]

#print axioms actSmart

end Printer
end Aperture.PRA.Finite.Expr
