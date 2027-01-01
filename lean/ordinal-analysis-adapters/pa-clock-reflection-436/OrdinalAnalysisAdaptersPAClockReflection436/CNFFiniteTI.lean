import OrdinalAnalysisAdaptersPAClockReflection436.CNFJumpInduction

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

def Progressive (k : Nat) (P : M→Prop) := ∀ a, domainM (lit k) a=O → Below k P a → P a

def FiniteTI (B : Nat→M→Prop) (k : Nat) : Prop := ∀ {n : Nat} (P : Relation (n+1)) (xs : Fin n→M),
    Progressive k (property B P xs) → ∀ a, domainM (lit k) a=O → property B P xs a

/-- Extend a legal prefix by a finite, possibly nonstandard-length tail.
The induction predicate is the actual quantified first-order extensionR
formula. It never assumes induction over arbitrary external subsets. -/
theorem extendTail {B : Nat→M→Prop} (I : FullInduction B) (k : Nat)
    {n : Nat} (P : Relation (n+1)) (xs : Fin n→M) (flag e : M)
    (prog : Progressive (k+1) (property B P xs))
    (available : ∀ d, domainM (lit k) d=O → (flag≠Z → lessM d e=O) → Jump (k+1) (property B P xs) d) :
    ∀ t p, tailAllowed flag e t → domainM (lit (k+1)) p=O → domainM (lit (k+1)) (appendM p t)=O → Below (k+1) (property B P xs) p → property B P xs (appendM p t) := by
  apply I.strongOn (extensionR (k+1) P) (Fin.cases flag (Fin.cases e xs)) (fun t=>extensionExact B (k+1) P xs t flag e)
  intro t ih p ht hp hpq below
  rcases splitWord t with z|⟨d,r,tc⟩
  · rw [z,appendRightZero]
    exact prog p hp below
  · have td := (appendDomainParts p t (lit k) hpq).2
    rw [tc] at td hpq ht
    obtain ⟨hd,hr⟩ := domainConsParts d r (lit k) td
    have hd' : flag≠Z→lessM d e=O := fun h=>(oneCut d r e).mp (ht h)
    have hr' : tailAllowed flag e r := fun h=>tailBelow d r e ((domainCheckIff _ _).mp td).1 (ht h)
    let p' := appendM p (consN d Z)
    have hp' : domainM (lit (k+1)) p'=O := appendShorten p (lit k) d r hpq
    have join : appendM p' r=appendM p (consN d r) := by
      change appendM (appendM p (consN d Z)) r=appendM p (consN d r)
      rw [appendAssoc,appendCons,appendZero]
    have below' := available d hd hd' p hp hp' below
    have hnew : domainM (lit (k+1)) (appendM p' r)=O := join.symm ▸ hpq
    have res := ih r (tc ▸ consGrows d r) p' hr' hp' hnew below'
    rw [join] at res
    rwa [tc]

/-- Progressivity of the genuine prefix jump, on the preceding finite CNF
cut. The strict prefix interval theorem supplies the tail to consume. -/
theorem jumpProgressive {B : Nat→M→Prop} (I : FullInduction B) (k : Nat)
    {n : Nat} (P : Relation (n+1)) (xs : Fin n→M)
    (prog : Progressive (k+1) (property B P xs)) :
    Progressive k (property B (jumpR (k+1) P) xs) := by
  intro e he lower
  apply (jumpExact B (k+1) P xs e).mpr
  intro p hp hpe below y hy hyb
  by_cases early : lessM y p=O
  · exact below y hy early
  · obtain ⟨eq,lt⟩ := prefixBoundary p y e early hyb
    let t:=drop (at1 wordLengthPR p) y
    have av : ∀ d,domainM (lit k) d=O→(O≠(Z:M)→lessM d e=O)→Jump (k+1) (property B P xs) d := by
      intro d hd he
      exact (jumpExact B (k+1) P xs d).mp (lower d hd (he (Equations.nz _)))
    have res := extendTail I k P xs O e prog av t p (fun _=>lt) hp (eq.symm ▸ hy) below
    rwa [eq] at res

/-- The zero cutoff contains precisely the empty CNF. -/
theorem finiteTI0 (B : Nat→M→Prop) : FiniteTI B 0 := by
  intro n P xs prog a ha
  have z := domainZeroOnly a ha
  apply prog a ha
  intro b hb lt
  rw [z,lessZeroRight] at lt
  exact False.elim (Equations.nz _ lt.symm)

/-- Each fixed exponentiation lifting step uses only the displayed
first-order model induction instances, and the unchanged comparator. -/
theorem finiteTISucc {B : Nat→M→Prop} (I : FullInduction B) (k : Nat) (TI : FiniteTI B k) : FiniteTI B (k+1) := by
  intro n P xs prog a ha
  have allJ := TI (jumpR (k+1) P) xs (jumpProgressive I k P xs prog)
  have av : ∀ d, domainM (lit k) d=O→((Z:M)≠Z→lessM d Z=O)→Jump (k+1) (property B P xs) d := by
    intro d hd _
    exact (jumpExact B (k+1) P xs d).mp (allJ d hd)
  have res := extendTail I k P xs Z Z prog av a Z (fun h=>False.elim (h rfl)) (zeroDomain _) (by rw [appendZero];exact ha)
    (by intro y hy lt;rw [lessZeroRight] at lt;exact False.elim (Equations.nz _ lt.symm))
  rwa [appendZero] at res

/-- Exact finite-cut transfinite induction for every external finite k,
over any PA model carrying its original first-order induction instances.
This does not assert the internally quantified union WO. -/
theorem finiteTI {B : Nat→M→Prop} (I : FullInduction B) (k : Nat) : FiniteTI B k := by
  induction k with
  | zero=>exact finiteTI0 B
  | succ k ih=>exact finiteTISucc I k ih

#print axioms extendTail
#print axioms jumpProgressive
#print axioms finiteTI
end BeeperPA.Ordinal.Coding.Model
