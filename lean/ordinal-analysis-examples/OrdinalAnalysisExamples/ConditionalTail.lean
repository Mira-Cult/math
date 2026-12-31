import OrdinalAnalysisExamples.ComparisonDegree
import ArithmeticCoding.Numeric
import OrdinalAnalysisExamples.OrdinalRankCoverage

/-! The literal conditional-tail order used in Article 1 Example 7.2
and Corollary 7.3. Its standard comparison and cut behavior are
verified; the claims about what a particular theory proves additionally
need its actual object-proof constructors and incompleteness theorem.
-/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.ConditionalTail
open OrdinalProperties.RelativeSearch
open Aperture Bridge Code Aperture.ComputabilityBridge

def seen (check : Nat → Bool) (i : Nat) := occurred (fun (_ : Nat) p => check p) 0 i

theorem seenIff (check : Nat → Bool) (i : Nat) : seen check i = true ↔ ∃ p ≤ i, check p=true :=
  occurred_iff 0 i

theorem seenMono (check : Nat → Bool) {i j : Nat} (h : i≤j) :
    seen check i = true → seen check j = true := by
  intro yes
  obtain ⟨p,b,ok⟩ := (seenIff check i).mp yes
  exact (seenIff check j).mpr ⟨p,b.trans h,ok⟩

def conditionalLess (check : Nat → Bool) (x y : Nat) : Prop :=
  x<y ∧ seen check x=false ∨ y<x ∧ seen check y=true

def conditionalTest (check : Nat → Bool) (x y : Nat) : Bool :=
  (x<y && !(seen check x)) || (y<x && seen check y)

theorem testExact (check : Nat → Bool) (x y : Nat) :
    conditionalTest check x y = true ↔ conditionalLess check x y := by
  simp [conditionalTest,conditionalLess]

theorem seenPR {c : Nat → Bool} (cp : Primrec c) : Primrec (seen c) :=
  (occurredPrim (show Primrec₂ (fun (_ : Nat) p => c p) from cp.comp Primrec.snd)).comp
    (Primrec.const 0) Primrec.id

theorem conditionalPR {c : Nat → Bool} (cp : Primrec c) : Primrec₂ (conditionalTest c) := by
  unfold Primrec₂ conditionalTest
  let ltP : Primrec₂ (fun a b : Nat => decide (a<b)) := Primrec.nat_lt.decide
  exact Primrec.or.comp (Primrec.and.comp ltP (Primrec.not.comp ((seenPR cp).comp Primrec.fst)))
    (Primrec.and.comp (ltP.comp Primrec.snd Primrec.fst) ((seenPR cp).comp Primrec.snd))

theorem literalConditional {c : Nat → Bool} (cp : Primrec c) :
    ∃ p : PR 2, ∀ x y, test p x y=1 ↔ conditionalLess c x y := by
  have f : Primrec₂ (fun x y => bif conditionalTest c x y then 1 else 0) :=
    Primrec.cond (conditionalPR cp) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨p,hp⟩ := literalPR₂ f
  exact ⟨p,fun x y => by rw [hp]; simp [testExact]⟩

theorem strictLinear (check : Nat → Bool) (x y : Nat) :
    x=y ∨ conditionalLess check x y ∨ conditionalLess check y x := by
  rcases Nat.lt_trichotomy x y with lt|eq|gt
  · cases h : seen check x
    · exact Or.inr (Or.inl (Or.inl ⟨lt,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨lt,h⟩))
  · exact Or.inl eq
  · cases h : seen check y
    · exact Or.inr (Or.inr (Or.inl ⟨gt,h⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨gt,h⟩))

theorem irrefl (check : Nat → Bool) (x : Nat) : ¬conditionalLess check x x := by
  simp [conditionalLess]

theorem trans (check : Nat → Bool) {x y z : Nat} :
    conditionalLess check x y → conditionalLess check y z → conditionalLess check x z := by
  intro h k
  rcases h with ⟨a,ax⟩|⟨a,ay⟩
  · rcases k with ⟨b,byy⟩|⟨b,bz⟩
    · exact Or.inl ⟨by omega,ax⟩
    · by_cases lt : x<z
      · exact Or.inl ⟨lt,ax⟩
      · have bad := seenMono check (show z≤x by omega) bz
        rw [ax] at bad; contradiction
  · rcases k with ⟨b,byy⟩|⟨b,bz⟩
    · rw [ay] at byy
      contradiction
    · exact Or.inr ⟨by omega,bz⟩

theorem exactFiniteCut (check : Nat → Bool) (m : Nat) (ok : seen check m=false) (x : Nat) :
    conditionalLess check x m ↔ x<m := by
  constructor
  · rintro (⟨lt,_⟩|⟨_,h⟩)
    · exact lt
    · rw [ok] at h; contradiction
  · intro lt
    refine Or.inl ⟨lt,?_⟩
    cases hx : seen check x
    · rfl
    · have bad := seenMono check lt.le hx
      rw [ok] at bad; contradiction

theorem consistentComparison (check : Nat → Bool) (con : ∀ p, check p=false) :
    ∀ x y, conditionalLess check x y ↔ x<y := by
  intro x y
  apply exactFiniteCut
  cases h : seen check y
  · rfl
  · obtain ⟨p,_,hit⟩ := (seenIff check y).mp h
    rw [con p] at hit; contradiction

theorem contradictionDescent (check : Nat → Bool) (p : Nat) (hit : check p=true) :
    ∀ n, conditionalLess check (p+n+1) (p+n) := by
  intro n
  exact Or.inr ⟨by omega,(seenIff check (p+n)).mpr ⟨p,by omega,hit⟩⟩

theorem conditionalWellFoundedIff (check : Nat → Bool) :
    WellFounded (conditionalLess check) ↔ ∀ p, check p=false := by
  constructor
  · intro wf p
    cases h : check p
    · rfl
    · have d := contradictionDescent check p h
      have impossible (x : Nat) (a : Acc (conditionalLess check) x) :
          ∀ n, x=p+n → False := by
        induction a with
        | intro x _ ih =>
          intro n eq
          subst x
          exact ih (p+n+1) (d n) (n+1) (by omega)
      exact False.elim (impossible p (wf.apply p) 0 (by omega))
  · intro con
    exact Subrelation.wf (fun h => (consistentComparison check con _ _).mp h) Nat.lt_wfRel.wf

#print axioms literalConditional
#print axioms exactFiniteCut
#print axioms conditionalWellFoundedIff
end OrdinalProperties.ConditionalTail
