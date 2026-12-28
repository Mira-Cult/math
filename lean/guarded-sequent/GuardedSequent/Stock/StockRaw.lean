import GuardedSequent.Normalize.DirectNormalizer
/-! Constructive intermediate trees. Every term carries an erased proof
that it passes the independent enriched input checker. -/
namespace RichGentzen.Stock
open Signed
open Internal (CutTree)
variable {k : Nat} {C D : Br} {x y a b t : E} {s : Nat}

structure L (k : Nat) (C : Br) (x y : E) where
  line : Line
  check : line.check k C = true
  ends : line.ends = (x,y)

namespace L
variable {u v : E}
def mono (h : L k C x y) (g : C ⊆ D) : L k D x y :=
  ⟨h.line,Direct.growLine h.check g,h.ends⟩
def hyp (e : pos (.eq x y) ∈ C) : L k C x y := ⟨.hyp x y,decide_eq_true e,rfl⟩
def refl (e : Gnd k x) : L k C x x := ⟨.refl x,decide_eq_true e.check,rfl⟩
def sym (h : L k C x y) : L k C y x := ⟨.sym h.line,h.check,by simp [Line.ends,h.ends]⟩
def trans (h : L k C x y) (g : L k C y u) : L k C x u :=
  ⟨.trans h.line g.line,by simp [Line.check,h.check,g.check,h.ends,g.ends],
    by simp [Line.ends,h.ends,g.ends]⟩
def succ (h : L k C x y) : L k C (.succ x) (.succ y) :=
  ⟨.succ h.line,h.check,by simp [Line.ends,h.ends]⟩
def inj (h : L k C (.succ x) (.succ y)) : L k C x y :=
  ⟨.inj x y h.line,by simp [Line.check,h.check,h.ends],rfl⟩
def add (h : L k C x y) (g : L k C u v) : L k C (.add x u) (.add y v) :=
  ⟨.add h.line g.line,by simp [Line.check,h.check,g.check],by simp [Line.ends,h.ends,g.ends]⟩
def mul (h : L k C x y) (g : L k C u v) : L k C (.mul x u) (.mul y v) :=
  ⟨.mul h.line g.line,by simp [Line.check,h.check,g.check],by simp [Line.ends,h.ends,g.ends]⟩
def addZ (h : Gnd k x) : L k C (.add x .zero) x := ⟨.addZ x,decide_eq_true h.check,rfl⟩
def addS (h : Gnd k x) (g : Gnd k y) : L k C (.add x (.succ y)) (.succ (.add x y)) :=
  ⟨.addS x y,by simp [Line.check,h.check,g.check],rfl⟩
def mulZ (h : Gnd k x) : L k C (.mul x .zero) .zero := ⟨.mulZ x,decide_eq_true h.check,rfl⟩
def mulS (h : Gnd k x) (g : Gnd k y) : L k C (.mul x (.succ y)) (.add (.mul x y) x) :=
  ⟨.mulS x y,by simp [Line.check,h.check,g.check],rfl⟩
end L

structure Raw (k : Nat) (C : Br) where
  tree : CutTree
  check : tree.check k C = true

namespace Raw
def mono (h : Raw k C) (g : C ⊆ D) : Raw k D :=
  ⟨.thin C h.tree,by
    simp only [CutTree.check,h.check,Bool.and_true,List.all_eq_true,decide_eq_true_eq]
    exact fun _ u => g u⟩

def bot (h : pos .bot ∈ C) : Raw k C := ⟨.bot,decide_eq_true h⟩
def clash (h : pos (.ap x y) ∈ C) (u : neg (.ap x y) ∈ C) : Raw k C :=
  ⟨.clash x y,by simp [CutTree.check,h,u]⟩
def clashE (p : L k C x y) (u : neg (.eq x y) ∈ C) : Raw k C :=
  ⟨.clashE p.line,by simp [CutTree.check,p.check,p.ends,u]⟩
def impossible (p : L k C (.succ x) .zero) : Raw k C :=
  ⟨.impossible x p.line,by simp [CutTree.check,p.check,p.ends]⟩
def notT (h : pos (.neg a) ∈ C) (p : Raw k (neg a::C)) : Raw k C :=
  ⟨.notT a p.tree,by simp [CutTree.check,h,p.check]⟩
def notF (h : neg (.neg a) ∈ C) (p : Raw k (pos a::C)) : Raw k C :=
  ⟨.notF a p.tree,by simp [CutTree.check,h,p.check]⟩
def andT (h : pos (.conj a b) ∈ C) (p : Raw k (pos a::pos b::C)) : Raw k C :=
  ⟨.andT a b p.tree,by simp [CutTree.check,h,p.check]⟩
def andF (h : neg (.conj a b) ∈ C) (p : Raw k (neg a::C)) (q : Raw k (neg b::C)) : Raw k C :=
  ⟨.andF a b p.tree q.tree,by simp [CutTree.check,h,p.check,q.check]⟩
def betaT (h : pos (.ap (.abs s a) t) ∈ C) (p : Raw k (pos (E.plug t 0 a)::C)) : Raw k C :=
  ⟨.betaT s a t p.tree,by simp [CutTree.check,h,p.check]⟩
def betaF (h : neg (.ap (.abs s a) t) ∈ C) (p : Raw k (neg (E.plug t 0 a)::C)) : Raw k C :=
  ⟨.betaF s a t p.tree,by simp [CutTree.check,h,p.check]⟩
def fresh (h : neg (.all s a) ∈ C) (p : Raw k (neg (E.plug (.p s (bound C)) 0 a)::C)) :
    Raw k C := ⟨.fresh s a (bound C) p.tree,by simp [CutTree.check,h,p.check]⟩
def allT (h : pos (.all s a) ∈ C) (v : OK k [] t (.obj s)) (p : Raw k (pos (E.plug t 0 a)::C)) :
    Raw k C := ⟨.allT s a t p.tree,by simp [CutTree.check,h,v.check,p.check]⟩
def cut (w : OK k [] a .fm) (p : Raw k (neg a::C)) (q : Raw k (pos a::C)) : Raw k C :=
  ⟨.cut a p.tree q.tree,by simp [CutTree.check,w.check,p.check,q.check]⟩
end Raw
end RichGentzen.Stock
