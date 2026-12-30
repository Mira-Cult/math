import OriginalSeedRecoder.Transport.ZeroTree

/-! Small term compiler for the changing-parameter induction rule.
The witness contains an actual PR symbol, not just existence of an
extension satisfying equations. -/
namespace Aperture.PRA.Finite
open Bridge Code
variable {M : Type} [Ops M] [Model M]

private theorem congr2 {α β γ : Type} (f : α → β → γ) {x y : α} {u v : β}
    (a : x = y) (b : u = v) : f x u = f y v := by rw [a,b]

structure Num (f : M → M) where
  code : PR 1
  eval : ∀ u : M, at1 code u = f u

structure Test (p : M → Prop) where
  code : PR 1
  eval : ∀ u : M, at1 code u = O ↔ p u

namespace Num
variable {f g h : M → M}

def arg : Num (M:=M) (fun u => u) := ⟨.proj 0,by intro u; unfold at1;rw [Equations.proj];rfl⟩
def zero : Num (M:=M) (fun _ => Z) := ⟨.zero,by intro u;exact Equations.zero _⟩
def oneN : Num (M:=M) (fun _ => O) := ⟨constant 1,by intro u;unfold at1;rw [constE];rfl⟩
def num (n : Nat) : Num (M:=M) (fun _ => lit n) := ⟨constant n,by intro u;exact constE ..⟩

def unary (a : PR 1) (x : Num f) : Num fun u => at1 a (f u) :=
  ⟨one a x.code, by
    intro u;unfold at1;rw [oneE];exact congrArg (at1 a) (x.eval u)⟩

def binary (a : PR 2) (x : Num f) (y : Num g) : Num fun u => at2 a (f u) (g u) :=
  ⟨two a x.code y.code, by
    intro u;unfold at1;rw [twoE];exact congr2 (at2 a) (x.eval u) (y.eval u)⟩

def ternary (a : PR 3) (x : Num f) (y : Num g) (z : Num h) :
    Num fun u => at3 a (f u) (g u) (h u) :=
  ⟨.comp a (push x.code (push y.code (push z.code Fin.elim0))), by
    intro u;unfold at1 at3;rw [Equations.comp];congr 1
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_
      (fun l => Fin.elim0 l) k) j) i
    · exact x.eval u
    · exact y.eval u
    · exact z.eval u⟩

def succ (x : Num f) : Num fun u => S (f u) := unary .succ x
def predecessor (x : Num f) : Num fun u => P (f u) := unary pred x
def fst (x : Num f) : Num fun u => F (f u) := unary first x
def snd (x : Num f) : Num fun u => G (f u) := unary second x
def addN (x : Num f) (y : Num g) : Num fun u => f u ⊕ₚ g u := binary plus y x
def subN (x : Num f) (y : Num g) : Num fun u => f u ⊖ₚ g u := binary minus y x
def pairCode (x : Num f) (y : Num g) : Num fun u => pairN (f u) (g u) :=
  ⟨pair x.code y.code, by
    intro u;unfold at1;rw [pairE];exact congr2 pairN (x.eval u) (y.eval u)⟩
def consCode (x : Num f) (y : Num g) : Num fun u => consN (f u) (g u) :=
  (x.pairCode y).succ
def treeCode (x : Num f) (y : Num g) (z : Num h) : Num fun u => tree (f u) (g u) (h u) :=
  x.consCode (y.pairCode z)
def hdN (x : Num f) : Num fun u => head (f u) := x.predecessor.fst
def tlN (x : Num f) : Num fun u => tail (f u) := x.predecessor.snd
def lower (x : Num f) : Num fun u => lo (f u) := x.tlN.fst
def upper (x : Num f) : Num fun u => hi (f u) := x.tlN.snd
def choose (x : Num f) (y : Num g) (z : Num h) : Num fun u => cond (f u) (g u) (h u) :=
  ternary switch x y z
def recursor (p : Recursor) (x : Num f) (y : Num g) : Num fun u => p.go (f u) (g u) :=
  binary p.term x y
end Num

namespace Test
variable {p q : M → Prop} {f g : M → M}

def eq (x : Num f) (y : Num g) : Test fun u => f u = g u :=
  ⟨eqIf x.code y.code (constant 1) .zero, by
    intro u;unfold at1
    by_cases e : f u = g u
    · rw [eqIfSame _ _ _ _ _ ((x.eval u).trans (e.trans (y.eval u).symm)),constE]
      exact ⟨fun _ => e,fun _ => rfl⟩
    · rw [eqIfDiff,Equations.zero]
      · exact ⟨fun h => False.elim (Equations.nz _ h.symm),fun h => False.elim (e h)⟩
      · intro h;exact e ((x.eval u).symm.trans (h.trans (y.eval u)))⟩

def branch (c : Test p) (x : Num f) (y : Num g) [∀ u, Decidable (p u)] :
    Num fun u => if p u then f u else g u :=
  ⟨eqIf c.code (constant 1) x.code y.code, by
    intro u;unfold at1
    by_cases e : p u
    · rw [eqIfSame,ite_eq_left e]
      · exact x.eval u
      · rw [constE]; exact (c.eval u).mpr e
    · rw [eqIfDiff,ite_eq_right e]
      · exact y.eval u
      · rw [constE]; exact fun h => e ((c.eval u).mp h)⟩

def or (a : Test p) (b : Test q) : Test fun u => p u ∨ q u :=
  ⟨eqIf a.code (constant 1) (constant 1) b.code, by
    intro u;unfold at1
    by_cases e : p u
    · rw [eqIfSame,constE]
      · exact ⟨fun _ => .inl e,fun _ => rfl⟩
      · rw [constE];exact (a.eval u).mpr e
    · rw [eqIfDiff,or_iff_right e]
      · exact b.eval u
      · rw [constE];exact fun h => e ((a.eval u).mp h)⟩

def and (a : Test p) (b : Test q) : Test fun u => p u ∧ q u :=
  ⟨eqIf a.code (constant 1) b.code .zero, by
    intro u;unfold at1
    by_cases e : p u
    · rw [eqIfSame,and_iff_right e]
      · exact b.eval u
      · rw [constE];exact (a.eval u).mpr e
    · rw [eqIfDiff,Equations.zero]
      · exact ⟨fun h => False.elim (Equations.nz _ h.symm),fun h => False.elim (e h.1)⟩
      · rw [constE];exact fun h => e ((a.eval u).mp h)⟩

def neg (a : Test p) : Test fun u => ¬p u :=
  ⟨eqIf a.code (constant 1) .zero (constant 1), by
    intro u;unfold at1
    by_cases e : p u
    · rw [eqIfSame,Equations.zero]
      · exact ⟨fun h => False.elim (Equations.nz _ h.symm),fun h => False.elim (h e)⟩
      · rw [constE];exact (a.eval u).mpr e
    · rw [eqIfDiff,constE]
      · exact ⟨fun _ => e, fun _ => rfl⟩
      · rw [constE];exact fun h => e ((a.eval u).mp h)⟩

def imp (a : Test p) (b : Test q) : Test fun u => p u → q u :=
  ⟨(a.neg.or b).code, by
    classical
    intro u;rw [(a.neg.or b).eval]
    exact ⟨fun h k => h.resolve_left (fun n => n k),
      fun h => if e : p u then .inr (h e) else .inl e⟩⟩

def ne (x : Num f) (y : Num g) : Test fun u => f u ≠ g u := (eq x y).neg
def le (x : Num f) (y : Num g) : Test fun u => f u ≤ₚ g u := eq (x.subN y) .zero
def lt (x : Num f) (y : Num g) : Test fun u => f u <ₚ g u := le x.succ y
end Test

theorem byNodes (p : M → M → Prop)
    (test : Test fun u => p (F u) (G u))
    (a b : M → M → M)
    (left : Num fun u => a (F u) (G u)) (right : Num fun u => b (F u) (G u))
    (leaf : ∀ e, p Z e)
    (fork : ∀ t l r e, p l (a (tree t l r) e) → p r (b (tree t l r) e) → p (tree t l r) e)
    (x e : M) : p x e := by
  let lc := pair (loP Fold.point) left.code
  let rc := pair (hiP Fold.point) right.code
  have ok : ∀ u : M, at1 test.code u = O := by
    apply treeInduction first test.code [lc,rc]
    intro w ih
    rw [test.eval]
    rcases splitTree (F w) with h|⟨t,l,r,h⟩
    · rw [h];exact leaf _
    · rw [h]
      have le : at1 lc w = pairN l (a (tree t l r) (G w)) := by
        unfold lc at1
        rw [pairE,loE,Fold.point,leftE,Equations.proj]
        change pairN (lo (F w)) (at1 left.code w) = _
        rw [left.eval,h,loTree]
      have re : at1 rc w = pairN r (b (tree t l r) (G w)) := by
        unfold rc at1
        rw [pairE,hiE,Fold.point,leftE,Equations.proj]
        change pairN (hi (F w)) (at1 right.code w) = _
        rw [right.eval,h,hiTree]
      have il := ih lc (by simp)
      have ir := ih rc (by simp)
      rw [le,fE,fstPair,fE,h,test.eval,fstPair,sndPair] at il
      rw [re,fE,fstPair,fE,h,test.eval,fstPair,sndPair] at ir
      have lt := lo_lt (treeNZ t l r)
      have rt := hi_lt (treeNZ t l r)
      rw [loTree] at lt
      rw [hiTree] at rt
      exact fork _ _ _ _ (il lt) (ir rt)
  have j := (test.eval _).mp (ok (pairN x e))
  rw [fstPair,sndPair] at j
  exact j

macro "cert_matrix" : tactic =>
  `(tactic| repeat' first
    | exact Num.arg | exact Num.zero | exact Num.oneN | apply Num.num
    | apply Num.lower | apply Num.upper | apply Num.hdN | apply Num.tlN
    | apply Num.fst | apply Num.snd | apply Num.succ | apply Num.predecessor
    | apply Num.treeCode | apply Num.consCode | apply Num.pairCode
    | apply Num.addN | apply Num.subN | apply Num.choose | apply Num.recursor
    | apply Num.unary | apply Num.binary | apply Num.ternary
    | apply Test.eq | apply Test.ne | apply Test.le | apply Test.lt
    | apply Test.neg | apply Test.imp | apply Test.and | apply Test.or)

#print axioms byNodes
end Aperture.PRA.Finite
