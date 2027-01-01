import OrdinalAnalysisAdaptersGroundReaderFunctional436.BoundedCounteredge
import OrdinalAnalysisAdaptersGroundReader436.TupleComparison
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.Elementary.WKLFinite
open Ground.Elementary Ground.Elementary.Functional
open Ground.Negative.WKLSimple
open Aperture.Bridge

/-- The original WKL axiom is a genuine checked source certificate.
The proof transformer is exercised on a derivation actually using that
axiom, not merely an RCA derivation reclassified as WKL. -/
def wklAxiom : L2Logic.ACA0.Certificate := .extra L2Logic.WKL0.sentence
theorem wklAxiomAccepted : L2Logic.RCA0.check true wklAxiom L2Logic.WKL0.sentence=true := by decide

theorem wklAxiomTranslation (Γ : List Ty) (e : Env Γ) :
    (actualWKLAsSimplePremise wklAxiom L2Logic.WKL0.sentence wklAxiomAccepted Γ e).Valid e :=
  actualWKLAsSimplePremise_valid _ _ _ _ _

/-- The existing identity-composed strict natural comparison has a
counteredge no later than the first read number. -/
theorem identityBound (f : F) : ∃ i≤f 0,Source.failure Tuple.identityTest f i := by
  classical
  apply Classical.byContradiction
  intro h
  have down : ∀ i≤f 0,f (i+1)<f i := by
    intro i hi
    have good : test Tuple.identityTest (f (i+1)) (f i)=1 := by
      apply Classical.byContradiction
      intro ng
      exact h ⟨i,hi,ng⟩
    rw [Tuple.identityAgrees,Tuple.test_zero] at good
    by_cases e:f (i+1)<f i
    · exact e
    · simp [e] at good
  have sum : ∀ n≤f 0+1,f n+n≤f 0 := by
    intro n
    induction n with
    | zero=>intro _; simp
    | succ n ih=>
      intro hn
      have p:=ih (by omega)
      have q:=down n (by omega)
      omega
  have last:=sum (f 0+1) (Nat.le_refl _)
  omega

def identityWitness : Term [] .nat := scanBounded Tuple.identityTest (.app .ask .zero)
theorem identityWitnessValid : Witness Tuple.identityTest identityWitness := by
  intro f
  exact scanBoundedSound _ _ f (identityBound f)

def emptyRen : Ren [] WContext := fun {_} i=>nomatch i

def identityOpen : Term WContext .nat :=
  identityWitness.rename emptyRen

theorem identityOpenValid (f : F) : Source.failure Tuple.identityTest f (identityOpen.den f actualEnv) := by
  unfold identityOpen
  rw [Term.rename_den emptyRen identityWitness f emptyD actualEnv (fun {_} i=>nomatch i)]
  exact identityWitnessValid f

def identityEliminated : Term [] .nat := eliminateCounteredge Tuple.identityTest identityOpen

theorem identityEliminatedValid : Witness Tuple.identityTest identityEliminated :=
  eliminateCounteredgeSound _ _ identityOpenValid

/-- The existing concrete accepted proof family and our independent
bounded-witness backend both use literally the same comparison. -/
theorem identityRegression : ∃ proof : L2Logic.ACA0.Certificate,
    Source.check true (Tuple.identityTest,proof)=true ∧
      Ground.Cache.Total (test Tuple.identityTest) (install Tuple.identityTest identityEliminated).2 := by
  obtain ⟨proof,h⟩:=Tuple.identityReader
  exact ⟨proof,(h true).1,installTotal identityEliminatedValid⟩

#print axioms wklAxiomTranslation
#print axioms identityEliminatedValid
#print axioms identityRegression
end Ground.Elementary.WKLFinite
