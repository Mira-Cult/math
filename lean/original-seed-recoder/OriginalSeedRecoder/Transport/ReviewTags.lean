import OriginalSeedRecoder.Transport.ReviewCourse

/-! Bounded proof tags in every model, including rejection of
    nonstandard tags. No external induction on model codes. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (leOrLt ltLit litInjective)

theorem bounded {x : M} {n : Nat} (h : x ≤ₚ lit n) :
    ∃ i : Nat, i ≤ n ∧ x = lit i := by
  induction n with
  | zero =>
    rcases ltOrEq h with lt|eq
    · exact False.elim (noSuccZ _ lt)
    · exact ⟨0,Nat.le_refl _,eq⟩
  | succ n ih =>
    rcases ltOrEq h with lt|eq
    · obtain ⟨j,b,e⟩ := ih (lePred lt)
      exact ⟨j,Nat.le.step b,e⟩
    · exact ⟨n+1,Nat.le_refl _,eq⟩

theorem picked {x : E} {n : Nat} {f : Nat → E} {b : E}
    {y : M} {t : Nat} (h : at1 x y = lit t) (l : t ≤ n) :
    at1 (Q.select x n f b) y = at1 (f t) y := by
  unfold Q.select at1
  rw [Exec.lessE,constE]
  have u : eval x (push y Fin.elim0) <ₚ lit (n+1) := by
    change at1 x y <ₚ lit (n+1)
    rw [h];exact ltLit (by omega)
  rw [Exec.small u]
  exact menuAt _ _ _ h l

theorem missed {x : E} {n : Nat} {f : Nat → E} {b : E}
    {y : M} (h : lit n <ₚ at1 x y) :
    at1 (Q.select x n f b) y = at1 b y := by
  unfold Q.select at1
  rw [Exec.lessE,constE]
  exact Exec.large h _ _

def tagP : E := left (left arg)
theorem tagEq (n : M) : at1 tagP (frame Q.pfStep n) = F n := by
  simp only [at1,tagP,pra_eval,frameF]

theorem allowed (x : M) (h : recognized x) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ 29 ∧ F x = lit j := by
  have bad : x = lit 3 → F x = lit 2 := by
    intro w;rw [w]
    have c := (diagonal (S (S (Z:M)))).1
    rw [triS,triS,triZ,addZ,addS,addZ] at c
    exact c
  unfold recognized Q.normProof at h
  rw [current] at h
  rcases leOrLt (F x) (lit 29) with lo|hi
  · obtain ⟨j,b,r⟩ := bounded lo
    cases j with
    | zero =>
      have a := picked (f:=Q.pfArm) (b:=constant 3) ((tagEq x).trans r) b
      have e : x = lit 3 := h.symm.trans (a.trans (constE 3 _))
      exact False.elim (Nat.noConfusion (litInjective 0 2 (r.symm.trans (bad e))))
    | succ j => exact ⟨j+1,by omega,b,r⟩
  · have a := missed (x:=tagP) (f:=Q.pfArm) (b:=constant 3) (y:=frame Q.pfStep x)
      (n:=29) (by rw [tagEq];exact hi)
    have e : x = lit 3 := h.symm.trans (a.trans (constE 3 _))
    rw [bad e] at hi
    exact False.elim (notLT _ (leTrans hi (leLiteral (show 2 ≤ 29 by decide))))

theorem decomp (x : M) (h : recognized x) :
    ∃ t : Nat, ∃ d p q : M, 1 ≤ t ∧ t ≤ 29 ∧ x = nodeN (lit t) d p q := by
  obtain ⟨t,a,b,e⟩ := allowed x h
  exact ⟨t,F (G x),F (G (G x)),G (G (G x)),a,b,by rw [nodeN,← e,pair_decode,pair_decode,pair_decode]⟩

theorem rootPositive {t : Nat} (h : 1 ≤ t) : (lit t : M) ≠ Z :=
  fun v => by have := litInjective t 0 v;omega

theorem nested {t : Nat} (h : 1 ≤ t) (d p q : M) :
    p <ₚ nodeN (lit t) d p q ∧ q <ₚ nodeN (lit t) d p q := by
  have a := Printer.size Q.machine (taskN (lit t) d p q Z) (by rw [taskTag];exact rootPositive h)
  rw [childA,childB,fstPair,fstPair,taskBlock,fstPair,sndPair,taskN,fstPair] at a
  exact ⟨leTrans (leSucc (leParts _ _)) a,leTrans (leSucc (leParts' _ _)) a⟩

#print axioms decomp
#print axioms nested
end Aperture.PRA.Finite.Checker
