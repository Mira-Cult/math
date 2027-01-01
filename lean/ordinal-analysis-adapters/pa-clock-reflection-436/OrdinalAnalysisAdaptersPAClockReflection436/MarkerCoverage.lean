import OrdinalAnalysisAdaptersPAClockReflection436.MarkerRosterSearch
import OrdinalAnalysisAdaptersPAClockReflection436.MarkerFalseAtoms
import PRALogic.ModelAutomation.BoundedGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

theorem bitOrEval {k:Nat}(p q:PR k)(v:Fin k→M):eval (bitOr p q) v=O↔eval p v=O∨eval q v=O:=by
  unfold bitOr;rw [eqIfE',constE]
  change (if eval p v=O then O else eval q v)=O↔_
  split <;> simp_all
theorem bitNotEval {k:Nat}(p:PR k)(v:Fin k→M):eval (bitNot p) v=O↔eval p v≠O:=by
  unfold bitNot;rw [eqIfE',constE,Equations.zero]
  change (if eval p v=O then Z else O)=O↔_
  split <;> simp_all [show (Z:M)≠O from fun h=>Equations.nz _ h.symm]
def eqGuard {k:Nat}(a b:PR k):PR k:=eqIf a b (constant 1) .zero
def atomicMarkPR : PR 1:=
  let s:=first
  let t:=one first second
  let truth:=two Identity.atomTruthPR second .zero
  bitAnd (bitOr (eqGuard t .zero) (eqGuard t (constant 1)))
    (bitOr (bitAnd (eqGuard s .zero) (bitNot truth)) (bitAnd (eqGuard s (constant 1)) truth))

theorem atomicMarkExact (a:M):at1 atomicMarkPR a=O↔SignedAtom a∧AtomFalse a:=by
  unfold atomicMarkPR eqGuard at1
  simp only [bitAndEval,bitOrEval,bitNotEval,eqGuardEval,oneE,twoE,Equations.zero,constE]
  change (F (G a)=Z∨F (G a)=O)∧((F a=Z∧¬Identity.atomTruth (G a) Z)∨(F a=O∧Identity.atomTruth (G a) Z))↔_
  unfold SignedAtom AtomFalse
  tauto

def Covered (q w k a:M):Prop:=F a=lit 3∨(SignedAtom a∧AtomFalse a)∨
    ∃m:M,member m w∧at3 goalMarkGuardPR q m k=O∧at1 goalMarkLiteralPR m=a
def coverPR : PR 1:=
  let w:=one first second
  let a:=one second (one second second)
  bitOr (eqGuard (one first a) (constant 3))
     (bitOr (one atomicMarkPR a) (two rosterFoundPR w (.proj 0)))
theorem coverExact (q w k a:M):at1 coverPR (candidateKey q w k a)=O↔Covered q w k a:=by
  unfold coverPR eqGuard at1
  simp only [bitOrEval,eqGuardEval,oneE,twoE,constE,Equations.proj]
  change F (G (G (G (candidateKey q w k a))))=lit 3∨at1 atomicMarkPR (G (G (G (candidateKey q w k a))))=O∨
    at2 rosterFoundPR (F (G (candidateKey q w k a))) (candidateKey q w k a)=O↔_
  simp only [candidateKey,fstPair,sndPair,atomicMarkExact]
  change F a=lit 3∨SignedAtom a∧AtomFalse a∨at2 rosterFoundPR w (candidateKey q w k a)=O↔_
  rw [rosterFoundExact]
  rfl

/-- Quantify over all actual sequent members using a bounded scan over
numeric codes. Every packed member is bounded by the whole word code. -/
def coverageCellPR : PR 2:=
  let a:=PR.proj (0:Fin 2)
  let d:=PR.proj (1:Fin 2)
  let seq:=one second (one second (one second d))
  let key:=pair (one first d) (pair (one first (one second d)) (pair (one first (one second (one second d))) a))
  eqIf (two memberPR' a seq) (constant 1) (one coverPR key) (constant 1)
def coveragePR : PR 2:=two (everyPR coverageCellPR) (inc (.proj 0)) (.proj 1)
theorem coverageCellExact (q w k s a:M):
    at2 coverageCellPR a (candidateKey q w k s)=O↔member a s→Covered q w k a:=by
  unfold coverageCellPR at2
  rw [eqIfE',constE,twoE,Equations.proj]
  simp only [oneE,Equations.proj]
  change (if member a (G (G (G (candidateKey q w k s)))) then _ else _)=O↔_
  rw [show G (G (G (candidateKey q w k s)))=s by simp [candidateKey,sndPair]]
  by_cases h:member a s
  · rw [ite_eq_left h]
    simp only [oneE,pairE,Equations.proj,constE]
    change at1 coverPR (pairN (F (candidateKey q w k s)) (pairN (F (G (candidateKey q w k s))) (pairN (F (G (G (candidateKey q w k s)))) a)))=O↔_
    simp only [candidateKey,fstPair,sndPair]
    change at1 coverPR (candidateKey q w k a)=O↔_
    rw [coverExact]
    exact ⟨fun h _=>h,fun H=>H h⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ hh=>False.elim (h hh),fun _=>rfl⟩
theorem coverageExact (q w k s:M):at2 coveragePR s (candidateKey q w k s)=O↔
    ∀a:M,member a s→Covered q w k a:=by
  unfold coveragePR at2
  rw [twoE,incE,Equations.proj,Equations.proj]
  change every coverageCellPR (S s) (candidateKey q w k s)=O↔_
  rw [everyExactModel]
  constructor
  · intro h a ha
    exact (coverageCellExact _ _ _ _ _).mp (h a (leSucc (memberCodeBound _ _ ha))) ha
  · intro h a _
    exact (coverageCellExact _ _ _ _ _).mpr (h a)
theorem markerGuardMono (q m k l:M)(h:at3 goalMarkGuardPR q m k=O)(le:k≤ₚl):
    at3 goalMarkGuardPR q m l=O:=by
  apply (goalMarkGuardExact _ _ _).mpr
  rcases (goalMarkGuardExact _ _ _).mp h with h|h
  · exact .inl ⟨h.1,h.2.1,envBoundMono _ _ _ h.2.2 le⟩
  · exact .inr ⟨h.1,h.2.1,h.2.2.1,leTrans h.2.2.2.1 le,leTrans h.2.2.2.2.1 le,leTrans h.2.2.2.2.2 le⟩
theorem coveredMono (q w w' k l a:M)(h:Covered q w k a)(le:k≤ₚl)
    (inc:∀m,member m w→member m w'):Covered q w' l a:=by
  rcases h with h|h|⟨m,hm,hg,hl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨m,inc _ hm,markerGuardMono _ _ _ _ hg le,hl⟩)
theorem coveredNoMember (f n w k a:M)(h:Covered (pairN f n) w k a):F a≠lit 2:=by
  intro h2
  rcases h with h|h|⟨m,hm,hg,hl⟩
  · exact litNe 3 2 (by decide) (h.symm.trans h2)
  · rcases h.1.1 with h|h
    · exact litNe 0 2 (by decide) (h.symm.trans h2)
    · exact litNe 1 2 (by decide) (h.symm.trans h2)
  · rcases goalMarkerSigned _ _ _ _ hg with hh|hh
    · rw [hl] at hh;exact litNe 0 2 (by decide) (hh.symm.trans h2)
    · rw [hl] at hh;exact litNe 1 2 (by decide) (hh.symm.trans h2)
theorem coveredAtomFalse (f n w k a:M)(h:Covered (pairN f n) w k a)(ha:SignedAtom a):AtomFalse a:=by
  rcases h with h|h|⟨m,hm,hg,hl⟩
  · rcases ha.1 with h0|h1
    · exact False.elim (litNe 3 0 (by decide) (h.symm.trans h0))
    · exact False.elim (litNe 3 1 (by decide) (h.symm.trans h1))
  · exact h.2
  · rw [←hl] at ha ⊢
    exact goalMarkerAtomReject _ _ _ _ hg ha
#print axioms coverageExact
#print axioms coveredAtomFalse
#print axioms coveredNoMember
end PALogic.Spec.PA.Signed.FalsePlan
