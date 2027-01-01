import OrdinalAnalysisAdaptersPAClockReflection436.CNFDynamicJump

/-! Exact finite-depth CNF transfinite induction, using full arithmetic
induction only on displayed first-order numerical Relation formulas.
The iteration is external over the finite cutoff, never an internal
unbounded WO assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace BeeperPA.Ordinal.Coding.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

/-- Extend a legal prefix by a finite, possibly nonstandard-length tail.
The induction predicate is the actual quantified first-order extensionR
formula. It never assumes induction over arbitrary external subsets. -/
theorem extendTailD {B : Nat→M→Prop} (I : FullInduction B) (k : M)
    {n : Nat} (P : Relation (n+1)) (xs : Fin n→M) (flag e : M)
    (prog : ProgressiveD (S k) (property B P xs))
    (available : ∀ d, domainM k d=O → (flag≠Z → lessM d e=O) → JumpD (S k) (property B P xs) d) :
    ∀ t p, tailAllowed flag e t → domainM (S k) p=O → domainM (S k) (appendM p t)=O → BelowD (S k) (property B P xs) p → property B P xs (appendM p t) := by
  apply I.strongOn (extensionD P) (Fin.cases flag (Fin.cases e (Fin.cases (S k) xs))) (fun t=>extensionDExact B P xs t flag e (S k))
  intro t ih p ht hp hpq below
  rcases splitWord t with z|⟨d,r,tc⟩
  · rw [z,appendRightZero]
    exact prog p hp below
  · have td := (appendDomainParts p t k hpq).2
    rw [tc] at td hpq ht
    obtain ⟨hd,hr⟩ := domainConsParts d r k td
    have hd' : flag≠Z→lessM d e=O := fun h=>(oneCut d r e).mp (ht h)
    have hr' : tailAllowed flag e r := fun h=>tailBelow d r e ((domainCheckIff _ _).mp td).1 (ht h)
    let p' := appendM p (consN d Z)
    have hp' : domainM (S k) p'=O := appendShorten p k d r hpq
    have join : appendM p' r=appendM p (consN d r) := by
      change appendM (appendM p (consN d Z)) r=appendM p (consN d r)
      rw [appendAssoc,appendCons,appendZero]
    have below' := available d hd hd' p hp hp' below
    have hnew : domainM (S k) (appendM p' r)=O := join.symm ▸ hpq
    have res := ih r (tc ▸ consGrows d r) p' hr' hp' hnew below'
    rw [join] at res
    rwa [tc]

/-- Progressivity of the genuine prefix jump, on the preceding finite CNF
cut. The strict prefix interval theorem supplies the tail to consume. -/
theorem jumpProgressiveD {B : Nat→M→Prop} (I : FullInduction B) (k : M)
    {n : Nat} (P : Relation (n+1)) (xs : Fin n→M)
    (prog : ProgressiveD (S k) (property B P xs)) :
    ProgressiveD k (fun e=>JumpD (S k) (property B P xs) e) := by
  intro e he lower p hp hpe below y hy hyb
  by_cases early : lessM y p=O
  · exact below y hy early
  · obtain ⟨eq,lt⟩ := prefixBoundary p y e early hyb
    let t:=drop (at1 wordLengthPR p) y
    have av : ∀ d,domainM k d=O→(O≠(Z:M)→lessM d e=O)→JumpD (S k) (property B P xs) d := by
      intro d hd he
      exact lower d hd (he (Equations.nz _))
    have res := extendTailD I k P xs O e prog av t p (fun _=>lt) hp (eq.symm ▸ hy) below
    rwa [eq] at res

theorem extendAllD {B : Nat→M→Prop} (I : FullInduction B) (k : M)
    {n : Nat} (P : Relation (n+1)) (xs : Fin n→M)
    (prog : ProgressiveD (S k) (property B P xs))
    (allJ : ∀ d, domainM k d=O→JumpD (S k) (property B P xs) d) :
    ∀ a, domainM (S k) a=O→property B P xs a := by
  intro a ha
  have av : ∀ d, domainM k d=O→((Z:M)≠Z→lessM d Z=O)→JumpD (S k) (property B P xs) d := by
    intro d hd _;exact allJ d hd
  have res := extendTailD I k P xs Z Z prog av a Z (fun h=>False.elim (h rfl)) (zeroDomain _) (by rw [appendZero];exact ha)
    (by intro y hy lt;rw [lessZeroRight] at lt;exact False.elim (Equations.nz _ lt.symm))
  rwa [appendZero] at res

#print axioms extendTailD
#print axioms jumpProgressiveD
#print axioms extendAllD
end BeeperPA.Ordinal.Coding.Model
