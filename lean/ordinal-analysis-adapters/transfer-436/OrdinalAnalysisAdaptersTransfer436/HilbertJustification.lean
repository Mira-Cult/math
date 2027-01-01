import OrdinalAnalysisAdaptersACA0436.SuccessorWF
import OrdinalAnalysisAdaptersPRA436.Certificates
import OrdinalAnalysisAdaptersPA436.Certificates
import OrdinalAnalysis.WeakBaseTransfer
import OrdinalAnalysisAdaptersTransfer436.SubsystemTransfer

/-! # Literal weak bases for the arithmetic Hilbert checkers

Search terms · checker soundness | coded omega model | successor well-order |
adjoin greatest point | object proof transport

Soundness is pointwise at a supplied valuation. A coded model is data with
its laws, not an assertion that a subsystem proves its own model exists.
The final section uses a separate, full interpretation of the two specific
well-order formulas, with the same PR comparison on all natural numbers.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.HilbertJustification
open Capability.Justification

section Restricted
open OrdinalAnalysisAdaptersRCA0WKL0436.Certificates

def restrictedBase (wkl : Bool) :=
  (calculus wkl).closedBase (checkerExact wkl) L2Logic.L2.Form.imp

theorem restrictedSound (wkl : Bool) (m : CodedModelValuation wkl) :
    BaseSoundness (restrictedBase wkl) ((semantics wkl).formula m) :=
  Calculus.closedBaseSound (checkerExact wkl) _ (fixedModelSoundness wkl m)
    (fun p => formulaMeaning wkl m p trivial) (m.compositional.imp m.nums m.sets)

theorem restrictedChecker (wkl : Bool) (m : CodedModelValuation wkl) :
    ObjectCheckerSound (restrictedBase wkl) ((semantics wkl).formula m) :=
  (restrictedSound wkl m).sound

theorem restrictedImplication (wkl : Bool) (m : CodedModelValuation wkl) :
    ImplicationSemantics (restrictedBase wkl) ((semantics wkl).formula m) :=
  (restrictedSound wkl m).implication

open PALogic.Spec.PA (Term)

def restrictedInjectivity (wkl : Bool) (t u : Term) :
    BaseImplication (restrictedBase wkl) (.eq (.succ t) (.succ u)) (.eq t u) :=
  ⟨L2Logic.ACA0.Certificate.ax (.pa2 t u),
    checkerRecognizes wkl (L2Logic.ACA0.Certificate.ax (.pa2 t u)) _ ⟨trivial, trivial, rfl⟩⟩

def restrictedProof (wkl : Bool) (t u : Term) :
    BaseProof (restrictedBase wkl) (.imp (.eq (.succ t) (.succ u)) (.eq t u)) :=
  restrictedInjectivity wkl t u

theorem restrictedEquality (wkl : Bool) (m : CodedModelValuation wkl) (t u : Term) :
    FormulaMeaning ((semantics wkl).formula m) (.eq t u)
      (t.eval (L2Logic.CodedOmega.lookup m.nums) = u.eval (L2Logic.CodedOmega.lookup m.nums)) :=
  ⟨m.compositional.eq m.nums m.sets t u⟩
end Restricted

section Analytical
open OrdinalAnalysisAdaptersAnalytical436

def analyticalBase (T : Spec) :=
  (calculus T).closedBase (checkerExact T) L2Logic.L2.Form.imp

theorem analyticalSound (T : Spec) (m : CodedModelValuation T) :
    BaseSoundness (analyticalBase T) ((semantics T).formula m) :=
  Calculus.closedBaseSound (checkerExact T) _ (fixedModelSoundness T m)
    (fun p => formulaMeaning T m p trivial) (m.compositional.imp m.nums m.sets)

theorem analyticalChecker (T : Spec) (m : CodedModelValuation T) :
    ObjectCheckerSound (analyticalBase T) ((semantics T).formula m) :=
  (analyticalSound T m).sound

theorem analyticalImplication (T : Spec) (m : CodedModelValuation T) :
    ImplicationSemantics (analyticalBase T) ((semantics T).formula m) :=
  (analyticalSound T m).implication
end Analytical

section Arithmetic
open OrdinalAnalysisAdaptersPA436.Certificates PALogic.Spec.PA

def paBase := calculus.closedBase checkerExact Form.imp

theorem paSound (ν : Env) : BaseSoundness paBase (semantics.formula ν) :=
  Calculus.closedBaseSound checkerExact _ (fixedModelSoundness ν)
    (fun p => closedFormulaMeaning ν p trivial) (fun _ _ => Iff.rfl)

theorem paChecker (ν : Env) : ObjectCheckerSound paBase (semantics.formula ν) :=
  (paSound ν).sound

theorem paImplication (ν : Env) : ImplicationSemantics paBase (semantics.formula ν) :=
  (paSound ν).implication

def paInjectivity (t u : Term) :
    BaseImplication paBase (.eq (.succ t) (.succ u)) (.eq t u) :=
  ⟨Certificate.pa2 t u, checkerRecognizes (Certificate.pa2 t u) _ ⟨trivial, rfl⟩⟩

def paProof (t u : Term) :
    BaseProof paBase (.imp (.eq (.succ t) (.succ u)) (.eq t u)) :=
  paInjectivity t u

theorem paEquality (ν : Env) (t u : Term) :
    FormulaMeaning (semantics.formula ν) (.eq t u) (t.eval ν = u.eval ν) :=
  ⟨Iff.rfl⟩
end Arithmetic

section Comprehension
open OrdinalAnalysisAdaptersACA0436.Certificates

def acaBase := calculus.closedBase checkerExact L2Logic.L2.Form.imp

theorem acaSound (m : CodedModelValuation) : BaseSoundness acaBase (semantics.formula m) :=
  Calculus.closedBaseSound checkerExact _ (fixedModelSoundness m)
    (fun p => formulaMeaning m p trivial) (m.compositional.imp m.nums m.sets)

theorem acaChecker (m : CodedModelValuation) : ObjectCheckerSound acaBase (semantics.formula m) :=
  (acaSound m).sound
end Comprehension

section Primitive
open OrdinalAnalysisAdaptersPRA436.Certificates Aperture.PRA Aperture.PRA.Object

/-- Specialize the PRA sequent checker to empty hypotheses. -/
def praBase := calculus.closedBase checkerExact Fm.imp

variable (M : Type) [Ops M] [Model M] (ν : Nat → M)

theorem praSound : BaseSoundness praBase ((semantics M).formula ν) :=
  Calculus.closedBaseSound checkerExact _ (fixedModelSoundness M ν)
    (fun p => closedFormulaMeaning M ν p trivial) (fun _ _ => Iff.rfl)

theorem praChecker : ObjectCheckerSound praBase ((semantics M).formula ν) :=
  (praSound M ν).sound

theorem praImplication : ImplicationSemantics praBase ((semantics M).formula ν) :=
  (praSound M ν).implication

open Aperture.PRA.Object.Certificates (Checked)

/-- PRA has an injectivity rule under hypotheses. Build and discharge
the successor equality explicitly to obtain the implication. -/
def praInjectivity (t u : Tm) :
    BaseImplication praBase (.eq t.succ u.succ) (.eq t u) :=
  let f := Fm.eq t.succ u.succ
  let h := Checked.hyp [f] f (List.mem_cons_self ..)
  let d := Checked.assemble (.inj [f] t u) rfl (fun i => Fin.cases h (fun j => Fin.elim0 j) i)
  let a := Checked.impI [] f (.eq t u) d
  ⟨a.proof, a.check_true⟩

def praProof (t u : Tm) :
    BaseProof praBase (.imp (.eq t.succ u.succ) (.eq t u)) :=
  praInjectivity t u

omit [Model M] in
theorem praEquality (t u : Tm) :
    FormulaMeaning ((semantics M).formula ν) (.eq t u) (t.val ν = u.val ν) :=
  ⟨Iff.rfl⟩
end Primitive

section GreatestPoint
open OrdinalAnalysisAdaptersACA0436.SuccessorWF
open OrdinalAnalysisAdaptersAnalytical436
open L2Logic.ACA0.PRWellFoundedness Aperture.Bridge Aperture.Code

variable (T : Spec) (p : PR 2)

/-- The standard full-set interpretation and implication syntax on the two
sides are identical. The same ACA₀ certificate passes the stronger checker.
Choice enters only through the source certificate in the transfer. -/
noncomputable def successor :
    ObjectRelativeWF (analyticalBase T) (order (adjoinTop p))
      (WellFoundedSpec (order p)) truth (wfF p) (wfF (adjoinTop p)) :=
  WeakBaseTransfer.relative (A := base) (B := analyticalBase T) (map := id)
    (t := truth) ⟨(Subsystems.extendACA T).transform, (Subsystems.extendACA T).sound⟩
    Iff.rfl Iff.rfl rfl (relative p)

noncomputable def successorImplication :
    BaseImplication (analyticalBase T) (wfF p) (wfF (adjoinTop p)) :=
  (successor T p).derivation

noncomputable def successorProof :
    BaseProof (analyticalBase T) (.imp (wfF p) (wfF (adjoinTop p))) :=
  successorImplication T p

theorem successorMeaning :
    FormulaMeaning truth (.imp (wfF p) (wfF (adjoinTop p)))
      (WellFoundedSpec (order p) → WellFoundedSpec (order (adjoinTop p))) :=
  (implicitRelative p).meaning

theorem successorImplicit :
    ImplicitRelativeWF (presentation T) (order (adjoinTop p))
      (WellFoundedSpec (order p)) truth (.imp (wfF p) (wfF (adjoinTop p))) where
  meaning := successorMeaning p
  derivation := checkerHostSound T _ _ (successorProof T p).accepted

end GreatestPoint
end OrdinalAnalysis.HilbertJustification
