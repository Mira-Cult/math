import OriginalSeedRecoder.Transport.ZeroFold

/-! Specialize the arithmetic recursor to the total pairing codes
used for syntax, with no external hypothesis of canonical decoding. -/
namespace Aperture.PRA.Finite
open Bridge Code
variable {M : Type} [Ops M] [Model M]

theorem tri_ge (x : M) : x ≤ₚ tri x := by
  rcases casesZS x with e|⟨i,e⟩
  · rw [e]; exact leZ _
  · rw [e,triS]; exact leSucc (leParts' _ _)

theorem first_le (x y : M) : x ≤ₚ pairN x y :=
  leTrans (leParts _ _) (leTrans (tri_ge _) (leParts _ _))

theorem pair_decode (x : M) : pairN (F x) (G x) = x := by
  refine Model.induction (fun i => pairN (F i) (G i) = i) (by pra_matrix) ?_ ?_ x
  · rw [fstZ,sndZ,pairN,addZ,addZ,triZ]
  · intro i ih
    have t := ih
    unfold pairN at t
    rcases casesZS (F i) with e|⟨k,e⟩
    · rw [e,addZero] at t
      have j : tri (S (G i)) = S i := by rw [triS,t]
      rw [fstS,sndSHit _ j,condZ,pairN,addZ,addZ,j]
    · rw [e,addSucc] at t
      have u : S (G i) ≤ₚ S (k ⊕ₚ G i) := leSucc (leParts' _ _)
      have r : tri (S (G i)) ≤ₚ i :=
        leTrans (triMono u) (leTrans (leParts _ (G i)) (by rw [t];exact leR _))
      have j : tri (S (G i)) ≠ S i := by
        intro a;rw [a] at r;exact notLT _ r
      rw [fstS,sndSMiss _ j,condS,e,predS,pairN,addS,addS,t]

theorem cons_decode {x : M} (h : x ≠ Z) : consN (head x) (tail x) = x := by
  rw [consN,head,tail,pair_decode,pos h]

theorem splitCons (x : M) : x = Z ∨ ∃ a b, x = consN a b := by
  by_cases e : x = Z
  · exact .inl e
  · exact .inr ⟨_,_,(cons_decode e).symm⟩

theorem head_lt {x : M} (h : x ≠ Z) : head x <ₚ x := by
  have e := leSucc (first_le (head x) (tail x))
  change head x <ₚ consN (head x) (tail x) at e
  rw [cons_decode h] at e;exact e

theorem tail_lt {x : M} (h : x ≠ Z) : tail x <ₚ x := by
  have e := consGrows (head x) (tail x)
  rw [cons_decode h] at e;exact e

/-- The two fields of a binary tree, with a tag that is itself
a packed arbitrary tuple. Zero is reserved for a leaf. -/
def tree (tag l r : M) := consN tag (pairN l r)
def lo (x : M) := F (tail x)
def hi (x : M) := G (tail x)
def loP (u : PR 1) := leftP (tl u)
def hiP (u : PR 1) := rightP (tl u)

theorem tree_decode {x : M} (h : x ≠ Z) : tree (head x) (lo x) (hi x) = x := by
  rw [tree,lo,hi,pair_decode,cons_decode h]

theorem splitTree (x : M) : x = Z ∨ ∃ tag l r, x = tree tag l r := by
  by_cases e : x = Z
  · exact .inl e
  · exact .inr ⟨_,_,_,(tree_decode e).symm⟩

theorem lo_lt {x : M} (h : x ≠ Z) : lo x <ₚ x := by
  have e := first_le (F (tail x)) (G (tail x))
  rw [pair_decode] at e
  exact leTrans (leSucc e) (tail_lt h)

theorem hi_lt {x : M} (h : x ≠ Z) : hi x <ₚ x := by
  have e := sndSmall (F (tail x)) (G (tail x))
  rw [pair_decode] at e
  exact leTrans (leSucc e) (tail_lt h)

@[pra_eval] theorem loE (x : PR 1) (a : Fin 1 → M) :
    eval (loP x) a = lo (eval x a) := by rw [loP,leftE,tailE];rfl
@[pra_eval] theorem hiE (x : PR 1) (a : Fin 1 → M) :
    eval (hiP x) a = hi (eval x a) := by rw [hiP,rightE,tailE];rfl
@[pra_eval] theorem loTree (t l r : M) : lo (tree t l r) = l := by
  rw [lo,tree,tailCons,fstPair]
@[pra_eval] theorem hiTree (t l r : M) : hi (tree t l r) = r := by
  rw [hi,tree,tailCons,sndPair]
@[pra_eval] theorem tagTree (t l r : M) : head (tree t l r) = t := headCons _ _
theorem treeNZ (t l r : M) : tree t l r ≠ Z := Equations.nz _

structure Recursor where
  base : PR 1
  leftEnv : PR 1
  rightEnv : PR 1
  join : PR 1

namespace Recursor
variable (p : Recursor)

/-- Environment transformers receive ⟨tree,environment⟩. Join receives
⟨⟨tree,environment⟩,⟨leftResult,rightResult⟩⟩. -/
def binary : Fold where
  base := p.base
  left := pair (loP Fold.point) p.leftEnv
  right := pair (hiP Fold.point) p.rightEnv
  combine := p.join
  rank := first

theorem leftAt (u : M) :
    at1 p.binary.left u = pairN (lo (F u)) (at1 p.leftEnv u) := by
  simp only [at1,binary,Fold.point,pra_eval,push,Fin.cases_zero]

theorem rightAt (u : M) :
    at1 p.binary.right u = pairN (hi (F u)) (at1 p.rightEnv u) := by
  simp only [at1,binary,Fold.point,pra_eval,push,Fin.cases_zero]

theorem good : p.binary.Good M := by
  intro u h
  change F u ≠ Z at h
  change F (at1 p.binary.left u) <ₚ F u ∧ F (at1 p.binary.right u) <ₚ F u
  rw [leftAt,rightAt,fstPair,fstPair]
  exact ⟨lo_lt h,hi_lt h⟩

def term : PR 2 := one p.binary.term (pair (.proj 0) (.proj 1))
def go (x e : M) := at2 p.term x e

theorem goE (x e : M) : p.go x e = at1 p.binary.term (pairN x e) := by
  unfold go at2 term
  rw [oneE,pairE,Equations.proj,Equations.proj];rfl

theorem leaf (e : M) : p.go Z e = at1 p.base (pairN Z e) := by
  rw [goE,Fold.leaf]
  · rfl
  · exact fstPair _ _

theorem fork (t l r e : M) :
    let u := pairN (tree t l r) e
    p.go (tree t l r) e =
      at1 p.join (pairN u (pairN (p.go l (at1 p.leftEnv u)) (p.go r (at1 p.rightEnv u)))) := by
  dsimp only
  rw [goE,Fold.node _ p.good,leftAt,rightAt,fstPair,loTree,hiTree,goE,goE]
  · rfl
  · change F (pairN (tree t l r) e) ≠ Z
    rw [fstPair]
    exact treeNZ t l r

end Recursor

#print axioms pair_decode
#print axioms Recursor.leaf
#print axioms Recursor.fork
end Aperture.PRA.Finite
