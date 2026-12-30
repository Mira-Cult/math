import OriginalSeedRecoder.Transport.ZeroEngine

/-! A binary fold with a rank different from the total instance
code. In particular children may contain greatly enlarged parameters.
The validity hypothesis concerns only the two local rank inequalities. -/
namespace Aperture.PRA.Finite
open Bridge Code
variable {M : Type} [Ops M] [Model M]

structure Fold extends Binary where
  rank : PR 1

namespace Fold
variable (p : Fold)

def guarded : Binary :=
  { p.toBinary with
    combine := chooseZero (one p.rank (leftP (.proj 0)))
      (one p.base (leftP (.proj 0))) p.combine }

def term : PR 1 := p.guarded.valueP p.rank (.proj 0)
def weight (x : M) := at1 p.rank x
def value (n x : M) := p.guarded.value n x

theorem termE (x : M) : at1 p.term x = p.value (p.weight x) x := by
  unfold term at1
  rw [Binary.valueE,Equations.proj]; rfl

theorem valueZ (x : M) : p.value Z x = at1 p.base x := p.guarded.valueZ x

theorem valueS (n x : M) : p.value (S n) x =
    cond (p.weight x) (at1 p.base x)
      (p.toBinary.merge x (p.value n (at1 p.left x)) (p.value n (at1 p.right x))) := by
  unfold value
  rw [Binary.valueS]
  unfold Binary.merge at1 guarded
  simp only [pra_eval,push,Fin.cases_zero]
  rfl

def Good (M : Type) [Ops M] :=
  ∀ x : M, p.weight x ≠ Z →
    p.weight (at1 p.left x) <ₚ p.weight x ∧ p.weight (at1 p.right x) <ₚ p.weight x

theorem atLeaf {x : M} (z : p.weight x = Z) (n : M) :
    p.value n x = at1 p.base x := by
  rcases casesZS n with e|⟨m,e⟩
  · rw [e,valueZ]
  · rw [e,valueS,z,condZ]

def measure := one p.rank (leftP (.proj 0 : PR 1))
def heightL := leftP (rightP (.proj 0 : PR 1))
def heightR := rightP (rightP (.proj 0 : PR 1))
def point := leftP (.proj 0 : PR 1)
def test : PR 1 :=
  let enough := add (sub p.measure heightL) (sub p.measure heightR)
  let a := p.guarded.valueP heightL point
  let b := p.guarded.valueP heightR point
  chooseZero enough (eqIf a b (constant 1) .zero) (constant 1)

def descend (f : PR 1) := pair (one f point)
  (pair (one pred heightL) (one pred heightR))

theorem measureE (u : M) : at1 p.measure u = p.weight (F u) := by
  unfold at1 measure
  rw [oneE,leftE,Equations.proj];rfl

theorem descendE (f : PR 1) (u : M) :
    at1 (descend f) u = pairN (at1 f (F u)) (pairN (P (F (G u))) (P (G (G u)))) := by
  simp only [at1,descend,heightL,heightR,point,pra_eval,push,Fin.cases_zero];rfl

theorem testE (u : M) :
    at1 p.test u = O ↔ (p.weight (F u) ≤ₚ F (G u) → p.weight (F u) ≤ₚ G (G u) →
      p.value (F (G u)) (F u) = p.value (G (G u)) (F u)) := by
  let l := p.weight (F u) ⊖ₚ F (G u)
  let r := p.weight (F u) ⊖ₚ G (G u)
  unfold at1 test
  rw [chooseE,addE,subE,subE]
  have eq : eval p.measure (push u Fin.elim0) = p.weight (F u) := p.measureE _
  simp only [heightL,heightR,leftE,rightE,Equations.proj,eq,push,Fin.cases_zero]
  by_cases h : l ⊕ₚ r = Z
  · have hl : l = Z := by
      have e := leParts l r; rw [h,LEq,subZ] at e; exact e
    have hr : r = Z := by
      have e := leParts' l r; rw [h,LEq,subZ] at e; exact e
    rw [h,condZ]
    have a : p.weight (F u) ≤ₚ F (G u) := hl
    have b : p.weight (F u) ≤ₚ G (G u) := hr
    rw [imp_iff_right a, imp_iff_right b]
    by_cases e : p.value (F (G u)) (F u) = p.value (G (G u)) (F u)
    · rw [eqIfSame]
      · rw [constE,iff_true_intro e]; exact iff_true_intro rfl
      · simp only [point,pra_eval,push,Fin.cases_zero];exact e
    · rw [eqIfDiff]
      · rw [Equations.zero,iff_false_intro e]; exact iff_false_intro (fun e => Equations.nz _ e.symm)
      · simp only [point,pra_eval,push,Fin.cases_zero];exact e
  · rw [condNZ h,constE]
    refine ⟨fun _ a b => ?_,fun _ => rfl⟩
    apply False.elim
    exact h (by rw [show l = Z from a,show r = Z from b,addZ])

theorem stable {M : Type} [Ops M] [Model M] (h : p.Good M) (u : M) :
    at1 p.test u = O := by
  apply treeInduction p.measure p.test [descend p.left, descend p.right] _ u
  intro w ih
  rw [testE]
  intro f g
  by_cases z : p.weight (F w) = Z
  · rw [p.atLeaf z,p.atLeaf z]
  have f' : S (P (F (G w))) = F (G w) := pos (by
    intro e; rw [e,LEq,subZ] at f;exact z f)
  have g' : S (P (G (G w))) = G (G w) := pos (by
    intro e; rw [e,LEq,subZ] at g;exact z g)
  have child (q : PR 1) (mem : descend q ∈ [descend p.left,descend p.right])
      (lt : p.weight (at1 q (F w)) <ₚ p.weight (F w)) :
      p.value (P (F (G w))) (at1 q (F w)) = p.value (P (G (G w))) (at1 q (F w)) := by
    have e := ih _ mem
    rw [descendE,measureE,measureE,fstPair,testE,sndPair,fstPair,sndPair,fstPair] at e
    apply e lt
    · apply lePred
      rw [f']
      exact leTrans lt f
    · apply lePred
      rw [g']
      exact leTrans lt g
  obtain ⟨l,r⟩ := h _ z
  rw [← f',← g',valueS,valueS,child _ (by simp) l,child _ (by simp) r]

theorem enough (h : p.Good M) {n x : M} (b : p.weight x ≤ₚ n) :
    p.value n x = at1 p.term x := by
  have i := (p.testE _).mp (p.stable h (pairN x (pairN n (p.weight x))))
  simp only [fstPair,sndPair] at i
  rw [termE]
  exact i b (leR _)

theorem leaf {x : M} (h : p.weight x = Z) : at1 p.term x = at1 p.base x := by
  rw [termE,p.atLeaf h]

theorem node (h : p.Good M) {x : M} (s : p.weight x ≠ Z) :
    at1 p.term x = p.toBinary.merge x (at1 p.term (at1 p.left x)) (at1 p.term (at1 p.right x)) := by
  obtain ⟨l,r⟩ := h x s
  have a : p.weight (at1 p.left x) ≤ₚ P (p.weight x) := by
    apply lePred; rw [pos s]; exact l
  have b : p.weight (at1 p.right x) ≤ₚ P (p.weight x) := by
    apply lePred; rw [pos s]; exact r
  rw [termE,← pos s,valueS,condNZ s,p.enough h a,p.enough h b]

#print axioms stable
#print axioms node
end Fold
end Aperture.PRA.Finite
