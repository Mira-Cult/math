import OrdinalAnalysisAdaptersACA0436.SuccessorWF
import OrdinalAnalysis.OperatorHigher
import OrdinalAnalysis.Examples
import OrdinalAnalysis.Adapters

/-! A concrete nonconstant family of input dilators A+X and the higher
operator D ↦ D∘(1+X). The exact literal ACA₀ successor-order implication
expresses preservation for every strictly linear PR presentation A. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersACA0436.PrefixDilatorPreservation
open OrdinalAnalysis OrdinalAnalysis.Capability.Operator OrdinalAnalysis.Examples
open OrdinalAnalysisAdaptersACA0436.SuccessorWF
open Aperture.Bridge Aperture.Code
open L2Logic.ACA0.PRWellFoundedness

structure LinearPR (p : PR 2) : Prop where
  irrefl : ∀ a, ¬test p a a=1
  trans : ∀ a b c,test p a b=1 → test p b c=1 → test p a c=1
  total : ∀ a b,a=b ∨ test p a b=1 ∨ test p b a=1

def seedOrder (p : PR 2) (h : LinearPR p) : RelationalOrder.{0} where
  Carrier:=Nat
  lt a b:=test p a b=1
  irrefl:=h.irrefl
  trans:=h.trans
  total:=h.total

def prefixFunctor (A : RelationalOrder.{0}) : OrderFunctor.{0} :=
  (OrderFunctor.constant A).binarySum identityFunctor

def insertOne : HigherOperator.{0} :=
  (HigherOperator.constant (prefixFunctor RelationalOrder.singleton)).composeInput

theorem prefixWF (A : RelationalOrder.{0}) :
    Nonempty (DilatorSpec (prefixFunctor A)) ↔ WellFounded A.lt := by
  constructor
  · rintro ⟨D⟩
    let E:=RelationalOrder.singleton
    let f (a : A.Carrier) : ((prefixFunctor A).obj E).Carrier:=⟨⟨false⟩,a⟩
    apply Subrelation.wf (r:=InvImage ((prefixFunctor A).obj E).lt f) _
      (InvImage.wf f (D.preserves.wf E RelationalOrder.singleton_wf))
    intro x y h
    exact PSigma.Lex.right _ h
  · intro h
    exact ⟨(DilatorSpec.constant h).binarySum identityDilator⟩

def topMap (p : PR 2) (h : LinearPR p) (n : Nat) :
    ((insertOne.obj (prefixFunctor (seedOrder p h))).obj (RelationalOrder.finite 0)).Carrier :=
  match n with
  | 0=>⟨⟨true⟩,⟨⟨false⟩,⟨()⟩⟩⟩
  | n+1=>⟨⟨false⟩,n⟩

/-- The added point is literally between the seed order and all
remaining input points. At the empty test object it is a
strict embedded copy of the numerical greatest-point extension. -/
theorem topMapStrict (p : PR 2) (h : LinearPR p) {a b : Nat}
    (e : test (adjoinTop p) a b=1) :
    ((insertOne.obj (prefixFunctor (seedOrder p h))).obj (RelationalOrder.finite 0)).lt
      (topMap p h a) (topMap p h b) := by
  cases a with
  | zero=>simp [adjoinTopExact] at e
  | succ a=>
    cases b with
    | zero=>exact PSigma.Lex.left _ _ ⟨rfl,rfl⟩
    | succ b=>
      apply PSigma.Lex.right
      change test p a b=1
      simpa [adjoinTopExact] using e

/-- No output at the empty argument is omitted by the literal numerical
coding, so this is not just an ordinal bound. -/
theorem topMapSurj (p : PR 2) (h : LinearPR p) : Function.Surjective (topMap p h) := by
  rintro ⟨⟨b⟩,x⟩
  cases b
  · change Nat at x
    exact ⟨x+1,rfl⟩
  · obtain ⟨⟨c⟩,y⟩:=x
    cases c
    · obtain ⟨u⟩:=y
      cases u
      exact ⟨0,rfl⟩
    · exact Fin.elim0 y.down

theorem topMapExact (p : PR 2) (h : LinearPR p) (a b : Nat) :
    ((insertOne.obj (prefixFunctor (seedOrder p h))).obj (RelationalOrder.finite 0)).lt
      (topMap p h a) (topMap p h b) ↔ test (adjoinTop p) a b=1 := by
  constructor
  · intro e
    cases a with
    | zero=>
      cases b with
      | zero=>exact False.elim (((insertOne.obj (prefixFunctor (seedOrder p h))).obj
          (RelationalOrder.finite 0)).irrefl _ e)
      | succ b=>
        cases e with
        | left _ _ e=>cases e.1
    | succ a=>
      cases b with
      | zero=>simp [adjoinTopExact]
      | succ b=>
        cases e with
        | left _ _ e=>cases e.2
        | right _ e=>
          change test p a b=1 at e
          simpa [adjoinTopExact] using e
  · exact topMapStrict p h

theorem outputWF (p : PR 2) (h : LinearPR p) :
    Nonempty (DilatorSpec (insertOne.obj (prefixFunctor (seedOrder p h)))) ↔
      WellFounded (fun a b=>test (adjoinTop p) a b=1) := by
  constructor
  · rintro ⟨D⟩
    exact Subrelation.wf (fun {_ _} e=>topMapStrict p h e)
      (InvImage.wf (topMap p h) (D.preserves.wf (RelationalOrder.finite 0) ⟨fun a=>Fin.elim0 a.down⟩))
  · intro w
    have seed : WellFounded (seedOrder p h).lt := by
      apply Subrelation.wf (r:=InvImage (fun a b : Nat=>test (adjoinTop p) a b=1) Nat.succ) _
        (InvImage.wf _ w)
      intro a b e
      change test (adjoinTop p) (a+1) (b+1)=1
      change test p a b=1 at e
      simpa [adjoinTopExact] using e
    obtain ⟨d⟩ := (prefixWF _).mpr seed
    obtain ⟨one⟩ := (prefixWF RelationalOrder.singleton).mpr RelationalOrder.singleton_wf
    exact ⟨d.compose one⟩

theorem meaningSeed (p : PR 2) (h : LinearPR p) :
    Capability.Justification.FormulaMeaning truth (wfF p)
      (Nonempty (DilatorSpec (prefixFunctor (seedOrder p h)))) := by
  constructor
  rw [(exactMeaning p).exact, prefixWF]
  exact ⟨fun w=>InvImage.wf (fun n : Nat=>(⟨n,trivial⟩ : (order p).Carrier)) w.wf,
    fun w=>⟨InvImage.wf Subtype.val w⟩⟩

theorem meaningOutput (p : PR 2) (h : LinearPR p) :
    Capability.Justification.FormulaMeaning truth (wfF (adjoinTop p))
      (Nonempty (DilatorSpec (insertOne.obj (prefixFunctor (seedOrder p h))))) := by
  constructor
  rw [(exactMeaning _).exact,outputWF]
  exact ⟨fun w=>InvImage.wf (fun n : Nat=>(⟨n,trivial⟩ : (order (adjoinTop p)).Carrier)) w.wf,
    fun w=>⟨InvImage.wf Subtype.val w⟩⟩

noncomputable def preservation (p : PR 2) (h : LinearPR p) :
    Capability.Justification.ObjectDilatorPreservation base insertOne (prefixFunctor (seedOrder p h))
      truth (wfF p) (wfF (adjoinTop p)) where
  premiseMeaning:=meaningSeed p h
  conclusionMeaning:=meaningOutput p h
  derivation:=implication p

structure PreservationTarget where
  objectBase : NamedBase
  higher : HigherOperator.{0}
  input : OrderFunctor.{0}
  truth : objectBase.presentation.Formula → Prop
  premise : objectBase.presentation.Formula
  conclusion : objectBase.presentation.Formula

abbrev PreservationDictionary (T : PreservationTarget) :=
  Capability.Justification.ObjectDilatorPreservation T.objectBase T.higher T.input T.truth T.premise T.conclusion

def preservationKey : Adapters.AdapterKey :=
  ⟨"ACA0", "Prefix dilators: actual insertion before the varying argument", some "ACA0"⟩

def preservationProfile (p : PR 2) (h : LinearPR p) : Adapters.Profile preservationKey PreservationTarget :=
  ⟨⟨base,insertOne,prefixFunctor (seedOrder p h),truth,wfF p,wfF (adjoinTop p)⟩⟩

noncomputable scoped instance preservationProvides (p : PR 2) (h : LinearPR p) :
    Adapters.Provides (preservationProfile p h) PreservationDictionary :=
  Adapters.provide (preservationProfile p h) PreservationDictionary (preservation p h)

noncomputable def preservationFromProfile (p : PR 2) (h : LinearPR p) :
    PreservationDictionary (preservationProfile p h).target :=
  Adapters.evidence (preservationProfile p h) PreservationDictionary

#print axioms prefixWF
#print axioms topMapSurj
#print axioms topMapExact
#print axioms outputWF
#print axioms preservation
#print axioms preservationFromProfile
end OrdinalAnalysisAdaptersACA0436.PrefixDilatorPreservation
