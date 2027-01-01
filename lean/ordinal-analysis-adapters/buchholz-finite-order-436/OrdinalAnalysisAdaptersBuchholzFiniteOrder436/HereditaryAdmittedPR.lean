import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HereditaryRawRecodePR
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.KB
open OrdinalAnalysis
open ClassicalBuchholz.DecoratedWordNumeric.Host (A1)
noncomputable section
attribute [local irreducible] admitted
variable {K L : Codes} {GK : Grammar K} {GL : Grammar L}
variable {F G : OrderFunctor.{0}}
variable {SF : Capability.Operator.FiniteSupport F} {SG : Capability.Operator.FiniteSupport G}
variable (D : RawArguments K GK F SF) (C : RawArguments L GL G SG)
variable (I : Capability.Operator.FunctorEmbedding F G) (R : RawRecoding D C I)

/-- A parser-backed PR implementation may reject malformed labels. On an
admitted input the support codes are all earlier admitted inputs, so
the actual numerical course still computes the exact intrinsic embedding. -/
theorem admittedCourseExact (step : PR 2)
    (stepExact : ∀ t table,admitted K t → test step t table=R.mapCode (previous t table) t)
    (hs : OrdinaryBH.PreservesSupport I SF SG) (t : (A1 K GK).Carrier) :
    unary (coursePR step) t.val=((D.asSyntax.induced C.asSyntax I hs C.decodeSurj).embed t).val := by
  let E:=D.asSyntax.induced C.asSyntax I hs C.decodeSurj
  change unary (coursePR step) t.val=(E.embed t).val
  generalize hn:t.val=n
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    let f : Nat → Nat:=previous t.val (pack (valueTable step t.val))
    have hf : ∀ a∈SF.support (A1 K GK) (D.decode t),f a.val=(E.embed a).val := by
      intro a ha
      have ha' := GK.supportBound a.val t.val ((D.decodedSupport t a).mp ha)
      have hsmall:a.val < n:=hn ▸ ha'
      change previous t.val (pack (valueTable step t.val)) a.val=(E.embed a).val
      unfold previous
      rw [ite_eq_left ha',unpack_pack,valueTableLookup step t.val a.val ha']
      change test step a.val (pack (valueTable step a.val))=_
      rw [←coursePRExact]
      exact ih _ hsmall a rfl
    have hrec : unary (coursePR step) t.val=R.mapCode f t.val := by
      rw [coursePRExact,stepExact t.val _ t.property]
    have he:=R.exactLabel E f (D.decode t) hf
    have hlabel : C.decode (E.embed t)=
        (I.component (A1 L GL)).embed ((F.map E).embed (D.decode t)) :=
      D.asSyntax.inducedLabel C.asSyntax I hs C.decodeSurj t
    have hcode := congrArg C.encode hlabel
    rw [C.decodeSpec] at hcode
    rw [←hn]
    exact hrec.trans ((congrArg (R.mapCode f) (D.decodeSpec t).symm).trans (he.trans hcode.symm))

#print axioms admittedCourseExact
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

