import OriginalSeedRecoder.Arithmetic.PRAOrder
namespace Aperture.PRA
open Bridge Code

variable {M : Type} [Ops M] [Model M] {k : Nat}

def tri (x : M) := at1 triangle x
def pairN (x y : M) := tri (x ⊕ₚ y) ⊕ₚ y
def F (x : M) := at1 first x
def G (x : M) := at1 second x

omit [Model M] in
@[pra_eval] theorem fE (x : M) : at1 first x = F x := rfl
omit [Model M] in
@[pra_eval] theorem gE (x : M) : at1 second x = G x := rfl
@[pra_eval] theorem pairE (x y : PR k) (v : Fin k → M) :
    eval (pair x y) v = pairN (eval x v) (eval y v) := by
  rw [pair,addE,oneE,addE]; rfl
theorem triZ : tri (Z:M) = Z := by
  unfold tri at1 triangle
  rw [Equations.recZ, Equations.zero]
theorem triS (x : M) : tri (S x) = S (tri x ⊕ₚ x) := by
  unfold tri at1 triangle
  rw [Equations.recS,incE,addE,Equations.proj,Equations.proj]; rfl

theorem triMono {a b : M} (h : a ≤ₚ b) : tri a ≤ₚ tri b := by
  have m : ∀ k, tri a ≤ₚ tri (a ⊕ₚ k) := by
    refine Model.induction (fun i => tri a ≤ₚ tri (a ⊕ₚ i)) (by pra_matrix) ?_ ?_
    · rw [addZ]; exact leR _
    · intro i ih
      rw [addS,triS]
      exact leTrans (leTrans ih (leParts _ _)) (leStep _)
  have t := m (b ⊖ₚ a)
  rw [invSub _ _ h] at t
  exact t

theorem fstZ : F (Z:M) = Z := by
  unfold F at1 first
  rw [Equations.recZ,Equations.zero]

theorem sndZ : G (Z:M) = Z := by
  unfold G at1 second
  rw [Equations.recZ,Equations.zero]

theorem fstS (x : M) : F (S x) = cond (G (S x)) (S (G x)) (P (F x)) := by
  unfold F at1 first
  rw [Equations.recS]
  simp only [chooseE,incE,oneE,Equations.proj]; rfl

theorem sndSHit (x : M) (h : tri (S (G x)) = S x) : G (S x) = Z := by
  unfold G at1 second
  rw [Equations.recS,eqIfSame, Equations.zero]
  rw [oneE,incE,incE,Equations.proj,Equations.proj]
  exact h

theorem sndSMiss (x : M) (h : tri (S (G x)) ≠ S x) : G (S x) = S (G x) := by
  unfold G at1 second
  rw [Equations.recS,eqIfDiff,incE,Equations.proj]
  · rfl
  · rw [oneE,incE,incE,Equations.proj,Equations.proj]
    exact h

/-- Walk along one diagonal. Its initial point is fixed at the outer induction. -/
theorem along (d : M) (h : F (tri d) = d ∧ G (tri d) = Z) :
    ∀ i, i ≤ₚ d → F (tri d ⊕ₚ i) = d ⊖ₚ i ∧ G (tri d ⊕ₚ i) = i := by
  refine Model.induction
    (fun i => i ≤ₚ d → F (tri d ⊕ₚ i) = d ⊖ₚ i ∧ G (tri d ⊕ₚ i) = i)
    (by pra_matrix) ?_ ?_
  · intro _
    rw [addZ,subZ]; exact h
  · intro i ih hit
    obtain ⟨e,r⟩ := ih (leTrans (leStep _) hit)
    have neq : tri (S (G (tri d ⊕ₚ i))) ≠ S (tri d ⊕ₚ i) := by
      rw [r]
      exact ltNe (leSucc (leTrans (triMono hit) (leParts _ _)))
    rw [addS,fstS,sndSMiss _ neq,condS,e,r,subS]
    exact ⟨rfl,rfl⟩

theorem diagonal (d : M) : F (tri d) = d ∧ G (tri d) = Z := by
  refine Model.induction (fun i : M => F (tri i) = i ∧ G (tri i) = Z)
    (by pra_matrix) ?_ ?_ d
  · rw [triZ,fstZ,sndZ]; exact ⟨rfl,rfl⟩
  · intro i ih
    have h := (along i ih i (leR _)).2
    have hit : tri (S (G (tri i ⊕ₚ i))) = S (tri i ⊕ₚ i) := by rw [h,triS]
    rw [triS,fstS,sndSHit _ hit,condZ,h]
    exact ⟨rfl,rfl⟩

@[pra_eval] theorem fstPair (x y : M) : F (pairN x y) = x :=
  ((along (x ⊕ₚ y) (diagonal _) y (leParts' _ _)).1.trans (cancelRight _ _))
@[pra_eval] theorem sndPair (x y : M) : G (pairN x y) = y :=
  (along (x ⊕ₚ y) (diagonal _) y (leParts' _ _)).2

theorem sndSmall (x y : M) : y ≤ₚ pairN x y := leParts' _ _

def consN (x y : M) := S (pairN x y)
def head (x : M) := F (P x)
def tail (x : M) := G (P x)
@[pra_eval] theorem headE (x : PR k) (v : Fin k → M) :
    eval (hd x) v = head (eval x v) := by rw [hd,oneE,oneE]; rfl
@[pra_eval] theorem tailE (x : PR k) (v : Fin k → M) :
    eval (tl x) v = tail (eval x v) := by rw [tl,oneE,oneE]; rfl
@[pra_eval] theorem headCons (x y : M) : head (consN x y) = x := by
  rw [head,consN,predS,fstPair]
@[pra_eval] theorem tailCons (x y : M) : tail (consN x y) = y := by
  rw [tail,consN,predS,sndPair]
theorem consGrows (x y : M) : S y ≤ₚ consN x y := leSucc (sndSmall _ _)

#print axioms fstPair
#print axioms sndPair
end Aperture.PRA
