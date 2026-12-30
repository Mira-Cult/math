import ArithmeticCoding.Word
import PRALogic.ModelArithmetic

/-! Model-generic bounded arithmetic, pairing and iteration. Extracted from the original seed recoder proofs; the packed namespace avoids conflicts with historical consumers. -/
namespace Aperture.PRA.Packed
open Bridge Code
variable {M : Type} [Ops M] [Model M]

def LEq (x y : M) := x ⊖ₚ y = Z
def LTh (x y : M) := LEq (S x) y
scoped infix:50 " ≤ₚ " => LEq
scoped infix:50 " <ₚ " => LTh

theorem subZero (x : M) : Z ⊖ₚ x = Z := by
  refine Model.induction (fun i : M => Z ⊖ₚ i = Z) (by pra_matrix) (subZ _) ?_ x
  intro i h
  rw [subS,h,predZ]

theorem subSS (x y : M) : S x ⊖ₚ S y = x ⊖ₚ y := by
  refine Model.induction (fun i => S x ⊖ₚ S i = x ⊖ₚ i) (by pra_matrix) ?_ ?_ y
  · rw [subS,subZ,predS,subZ]
  · intro i h
    rw [subS,h,subS]

theorem subSelf (x : M) : x ⊖ₚ x = Z := by
  refine Model.induction (fun i : M => i ⊖ₚ i = Z) (by pra_matrix) (subZ _) ?_ x
  intro i h
  rw [subSS,h]

theorem subAdd (x y z : M) : x ⊖ₚ (y ⊕ₚ z) = x ⊖ₚ y ⊖ₚ z := by
  refine Model.induction (fun i => x ⊖ₚ (y ⊕ₚ i) = x ⊖ₚ y ⊖ₚ i) (by pra_matrix) ?_ ?_ z
  · rw [addZ,subZ]
  · intro i h
    rw [addS,subS,h,subS]

theorem cancelRight (x y : M) : x ⊕ₚ y ⊖ₚ y = x := by
  refine Model.induction (fun i => x ⊕ₚ i ⊖ₚ i = x) (by pra_matrix) ?_ ?_ y
  · rw [addZ,subZ]
  · intro i h
    rw [addS,subSS,h]

theorem cancelLeft (x y : M) : x ⊕ₚ y ⊖ₚ x = y := by rw [addComm,cancelRight]

theorem addBack (x y : M) : x ⊖ₚ y ≠ Z → (x ⊖ₚ y) ⊕ₚ y = x := by
  refine Model.induction (fun i => x ⊖ₚ i ≠ Z → (x ⊖ₚ i) ⊕ₚ i = x) (by pra_matrix) ?_ ?_ y
  · intro _
    rw [addZ,subZ]
  · intro i ih h
    have ne : x ⊖ₚ i ≠ Z := by
      intro e
      exact h (by rw [subS,e,predZ])
    rw [subS,addS,← addSucc,pos ne,ih ne]

theorem invSub (x y : M) : x ≤ₚ y → x ⊕ₚ (y ⊖ₚ x) = y := by
  refine Model.induction (fun i => x ≤ₚ i → x ⊕ₚ (i ⊖ₚ x) = i) (by pra_matrix) ?_ ?_ y
  · intro h
    unfold LEq at h
    rw [subZ] at h
    rw [h,subZ,addZ]
  · intro i h u
    unfold LEq at u
    rw [subS] at u
    by_cases v : x ⊖ₚ i = Z
    · have e := h v
      have t : S i = x ⊕ₚ S (i ⊖ₚ x) := by rw [addS,e]
      conv => lhs; rw [t,cancelLeft]
      exact t.symm
    · have r := pos v
      rw [u] at r
      have e : x = S i := by
        have t := addBack x i v
        rw [← r,addSucc,addZero] at t
        exact t.symm
      rw [e,subSelf,addZ]

variable {x y z : M} {k : Nat}

theorem leZ (x : M) : Z ≤ₚ x := subZero _
theorem leR (x : M) : x ≤ₚ x := subSelf _
theorem leParts (x y : M) : x ≤ₚ x ⊕ₚ y := by
  unfold LEq; rw [subAdd,subSelf,subZero]
theorem leParts' (x y : M) : y ≤ₚ x ⊕ₚ y := by rw [addComm]; exact leParts _ _
theorem leStep (x : M) : x ≤ₚ S x := by unfold LEq; rw [subS,subSelf,predZ]
theorem leSucc (h : x ≤ₚ y) : S x ≤ₚ S y := by unfold LEq; rw [subSS]; exact h
theorem lePred (h : S x ≤ₚ S y) : x ≤ₚ y := by unfold LEq at h; rw [subSS] at h; exact h
theorem leTrans (h : x ≤ₚ y) (t : y ≤ₚ z) : x ≤ₚ z := by
  have e := invSub _ _ t
  unfold LEq
  conv => lhs; rhs; rw [← e]
  rw [subAdd,show x ⊖ₚ y = Z from h,subZero]
theorem noSuccZ (x : M) : ¬ S x ≤ₚ Z := by
  unfold LEq; rw [subZ]; exact Equations.nz _
theorem notLT (x : M) : ¬ x <ₚ x := by
  intro h
  have e : S Z ⊕ₚ x = S x := by rw [addSucc,addZero]
  unfold LTh LEq at h
  rw [← e,cancelRight] at h
  exact Equations.nz _ h
theorem ltNe (h : x <ₚ y) : x ≠ y := fun e => notLT _ (e ▸ h)
theorem leAddRight (h : x ≤ₚ y) (c : M) : x ⊕ₚ c ≤ₚ y ⊕ₚ c := by
  refine Model.induction (fun i => x ⊕ₚ i ≤ₚ y ⊕ₚ i) (by pra_matrix) ?_ ?_ c
  · rw [addZ,addZ]; exact h
  · intro i ih; rw [addS,addS]; exact leSucc ih
theorem leAddLeft (c : M) (h : x ≤ₚ y) : c ⊕ₚ x ≤ₚ c ⊕ₚ y := by
  rw [addComm c x,addComm c y]
  exact leAddRight h c
theorem ltOrEq (h : x ≤ₚ y) : x <ₚ y ∨ x = y := by
  by_cases e : y ⊖ₚ x = Z
  · have t := invSub _ _ h
    rw [e,addZ] at t
    exact .inr t
  · have t := invSub _ _ h
    rw [← pos e,addS,← addSucc] at t
    exact .inl (show S x ≤ₚ y from t ▸ leParts (S x) (P (y ⊖ₚ x)))
theorem ltDiff (h : x <ₚ y) : y ⊖ₚ x = S (y ⊖ₚ S x) := by
  have ne : y ⊖ₚ x ≠ Z := by
    intro e
    have t := invSub x y (leTrans (leStep _) h)
    rw [e,addZ] at t
    exact ltNe h t
  rw [subS,pos ne]
theorem eqIfSame (x y u v : PR k) (a : Fin k → M) (h : eval x a = eval y a) :
    eval (eqIf x y u v) a = eval u a := by
  rw [eqIf,chooseE,addE,subE,subE,h,subSelf,addZ,condZ]
theorem eqIfDiff (x y u v : PR k) (a : Fin k → M) (h : eval x a ≠ eval y a) :
    eval (eqIf x y u v) a = eval v a := by
  rw [eqIf,chooseE,addE,subE,subE]
  refine condNZ ?_ _ _
  intro e
  have h₁ : eval x a ≤ₚ eval y a := by
    have t := leParts (eval x a ⊖ₚ eval y a) (eval y a ⊖ₚ eval x a)
    rw [e,LEq,subZ] at t; exact t
  have t := leParts' (eval x a ⊖ₚ eval y a) (eval y a ⊖ₚ eval x a)
  rw [e,LEq,subZ] at t
  have w := invSub _ _ h₁
  rw [t,addZ] at w
  exact h w

end Aperture.PRA.Packed
namespace Aperture.PRA.Packed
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
end Aperture.PRA.Packed
namespace Aperture.PRA.Packed
open Bridge Code

variable {M : Type} [Ops M] [Model M] {k : Nat}

def run (u : PR 1) (n s : M) := at2 (iterate u) n s

omit [Model M] in
@[pra_eval] theorem iterE (u : PR 1) (n z : M) : at2 (iterate u) n z = run u n z := rfl

@[pra_eval] theorem runZ (u : PR 1) (s : M) : run u Z s = s := by
  unfold run at2 iterate
  rw [Equations.recZ,Equations.proj]; rfl

@[pra_eval] theorem runS (u : PR 1) (i s : M) : run u (S i) s = at1 u (run u i s) := by
  unfold run at2 iterate
  rw [Equations.recS,oneE,Equations.proj]; rfl

theorem runPlus (u : PR 1) (i j s : M) :
    run u (i ⊕ₚ j) s = run u j (run u i s) := by
  refine Model.induction (fun n => run u (i ⊕ₚ n) s = run u n (run u i s)) (by pra_matrix) ?_ ?_ j
  · rw [addZ,runZ]
  · intro n ih; rw [addS,runS,ih,runS u n]

theorem runStable {u : PR 1} {s : M} (h : at1 u s = s) (n : M) : run u n s = s := by
  refine Model.induction (fun i => run u i s = s) (by pra_matrix) (runZ _ _) ?_ n
  intro i ih; rw [runS,ih,h]

theorem pad {u : PR 1} {s t n m : M} (h : run u n s = t)
    (frozen : at1 u t = t) (more : n ≤ₚ m) : run u m s = t := by
  have e := runPlus u n (m ⊖ₚ n) s
  rw [invSub _ _ more,h,runStable frozen] at e
  exact e


end Aperture.PRA.Packed
namespace Aperture.PRA.Packed
open Bridge Code
variable {M : Type} [Ops M] [Model M]
theorem decodePair (x : M) : pairN (F x) (G x) = x := by
  refine Model.induction (fun i => pairN (F i) (G i) = i) (by pra_matrix) ?_ ?_ x
  · rw [fstZ,sndZ,pairN,addZ,addZ,triZ]
  · intro i ih
    unfold pairN at ih
    rcases casesZS (F i) with e|⟨k,e⟩
    · rw [e,addZero] at ih
      have j : tri (S (G i)) = S i := by rw [triS,ih]
      rw [fstS,sndSHit _ j,condZ,pairN,addZ,addZ,j]
    · rw [e,addSucc] at ih
      have u : S (G i) ≤ₚ S (k ⊕ₚ G i) := leSucc (leParts' _ _)
      have j : tri (S (G i)) ≠ S i := by
        intro h
        have r := leTrans (triMono u) (leParts _ (G i))
        rw [ih,h] at r
        exact notLT _ r
      rw [fstS,sndSMiss _ j,condS,e,predS,pairN,addS,addS,ih]

theorem splitWord (x : M) : x = Z ∨ ∃ a t, x = consN a t := by
  rcases casesZS x with h|⟨y,rfl⟩
  · exact .inl h
  · exact .inr ⟨F y, G y, congrArg S (decodePair y).symm⟩

theorem leOrLt (x y : M) : x ≤ₚ y ∨ y <ₚ x := by
  by_cases h : x ⊖ₚ y = Z
  · exact .inl h
  · right
    have e := addBack x y h
    rw [← pos h,addComm,addS,← addSucc] at e
    exact e ▸ leParts (S y) (P (x ⊖ₚ y))

theorem ltIfYes {k : Nat} (a b u v : PR k) (xs : Fin k → M)
    (h : eval a xs <ₚ eval b xs) : eval (ltIf a b u v) xs = eval u xs := by
  rw [ltIf,chooseE,subE,condNZ]
  intro he
  exact notLT (eval a xs) (leTrans h he)

theorem ltIfNo {k : Nat} (a b u v : PR k) (xs : Fin k → M)
    (h : eval b xs ≤ₚ eval a xs) : eval (ltIf a b u v) xs = eval v xs := by
  rw [ltIf,chooseE,subE,h,condZ]

theorem measureEnough (u μ : PR 1) (h : ∀ s : M, at1 u s=s ∨ at1 μ (at1 u s)<ₚ at1 μ s)
    (s : M) : at1 u (run u (at1 μ s) s)=run u (at1 μ s) s := by
  let f := fun i => run u i s
  let b := at1 μ s
  have t : ∀ i, at1 u (f i) = f i ∨ i ⊕ₚ at1 μ (f i) ≤ₚ b := by
    refine Model.induction (fun i => at1 u (f i) = f i ∨ i ⊕ₚ at1 μ (f i) ≤ₚ b)
      (by unfold f b; pra_matrix) ?_ ?_
    · right; rw [addZero]; simp only [f,runZ,b]; exact leR _
    · intro i ih
      have e : f (S i)=at1 u (f i) := runS ..
      rw [e]
      rcases h (f i) with st|lt
      · left; rw [st,st]
      · rcases ih with st|hb
        · rw [st] at lt; exact False.elim (notLT _ lt)
        · right
          rw [addSucc,←addS]
          exact leTrans (leAddLeft i lt) hb
  rcases t b with st|hb
  · exact st
  · rcases h (f b) with st|lt
    · exact st
    · have u := leTrans (leAddLeft b lt) hb
      rw [addS] at u
      exact False.elim (notLT _ (leTrans (leSucc (leParts _ _)) u))

theorem measurePad (u μ : PR 1) (h : ∀ s : M, at1 u s=s ∨ at1 μ (at1 u s)<ₚ at1 μ s)
    (s fuel : M) (hf : at1 μ s≤ₚ fuel) :
    run u fuel s=run u (at1 μ s) s :=
  pad rfl (measureEnough u μ h s) hf

#print axioms measureEnough
#print axioms decodePair
end Aperture.PRA.Packed

namespace Aperture.PRA.Packed
open Bridge Code
variable {M : Type} [Ops M] [Model M]

theorem litInjective (a b : Nat) (h : (lit a : M)=lit b) : a=b := by
  induction a generalizing b with
  | zero =>
    cases b
    · rfl
    · exact False.elim (Equations.nz _ h.symm)
  | succ a ih =>
    cases b
    · exact False.elim (Equations.nz _ h)
    · exact congrArg Nat.succ (ih _ (Equations.inj _ _ h))

theorem triSelf (x : M) : x≤ₚ tri x := by
  refine Model.induction (fun x : M => x≤ₚ tri x) (by pra_matrix) ?_ ?_ x
  · exact leZ _
  · intro i ih
    rw [triS]
    exact leSucc (leTrans ih (leParts _ _))

theorem fstSmall (x y : M) : x≤ₚ pairN x y :=
  leTrans (leTrans (leParts x y) (triSelf _)) (leParts _ _)

theorem consHeadGrows (x y : M) : x<ₚ consN x y := leSucc (fstSmall _ _)

end Aperture.PRA.Packed


namespace Aperture.PRA.Packed
open Bridge Code
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M] {k : Nat}
theorem eqIfE' (a b u v : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (eqIf a b u v) xs=if Aperture.PRA.eval a xs=Aperture.PRA.eval b xs then Aperture.PRA.eval u xs else Aperture.PRA.eval v xs := by
  split
  · exact eqIfSame _ _ _ _ _ (by assumption)
  · exact eqIfDiff _ _ _ _ _ (by assumption)

end Aperture.PRA.Packed
