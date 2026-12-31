import OrdinalAnalysis.OrdinaryBHEmbedding
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.NumericBHSyntax
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open OrdinalAnalysis
open ClassicalBuchholz.DecoratedWordNumeric.Host (A1)
open scoped Classical
noncomputable section
attribute [local irreducible] admitted
variable {K L : Codes} {GK : Grammar K} {GL : Grammar L}
variable {F G : OrderFunctor.{0}}
variable {SF : Capability.Operator.FiniteSupport F} {SG : Capability.Operator.FiniteSupport G}
variable (D : RawArguments K GK F SF) (C : RawArguments L GL G SG)
variable (I : Capability.Operator.FunctorEmbedding F G)

/-- A numerical label recoding, with mathematical correctness required
only for the finite support of the actual admitted input label. -/
structure RawRecoding where
  mapCode : (Nat→Nat)→Nat→Nat
  exactLabel : ∀ (E : RelationalEmbedding (A1 K GK) (A1 L GL)) (f : Nat→Nat) (w : (F.obj (A1 K GK)).Carrier),
    (∀ a∈SF.support (A1 K GK) w,f a.val=(E.embed a).val) →
    mapCode f (D.encode w)=C.encode ((I.component (A1 L GL)).embed ((F.map E).embed w))

/-- Hereditary numerical recoder. The callback is defined only on smaller
codes, defaulting to zero off that domain; exact support bounds guarantee
the default is never used on a support of an admitted input. -/
def rawRecoder (labelMap : (Nat→Nat)→Nat→Nat) (t : Nat) : Nat :=
  labelMap (fun a=>if _h:a<t then rawRecoder labelMap a else 0) t
termination_by t
decreasing_by exact _h

variable (R : RawRecoding D C I)
theorem rawRecoderExact (hs : OrdinaryBH.PreservesSupport I SF SG) (t : (A1 K GK).Carrier) :
    rawRecoder R.mapCode t.val =
      ((D.asSyntax.induced C.asSyntax I hs C.decodeSurj).embed t).val := by
  let E:=D.asSyntax.induced C.asSyntax I hs C.decodeSurj
  change rawRecoder R.mapCode t.val=(E.embed t).val
  generalize hn:t.val=n
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih=>
    let f : Nat→Nat:=fun a=>if a<t.val then rawRecoder R.mapCode a else 0
    have hf : ∀ a∈SF.support (A1 K GK) (D.decode t),f a.val=(E.embed a).val := by
      intro a ha
      have ha' := GK.supportBound a.val t.val ((D.decodedSupport t a).mp ha)
      have hsmall:a.val<n:=hn ▸ ha'
      change (if a.val<t.val then rawRecoder R.mapCode a.val else 0)=(E.embed a).val
      rw [ite_eq_left ha']
      exact ih _ hsmall a rfl
    have hrec : rawRecoder R.mapCode t.val=R.mapCode f t.val := by
      rw [rawRecoder]
      rfl
    have he:=R.exactLabel E f (D.decode t) hf
    have hlabel : C.decode (E.embed t)=
        (I.component (A1 L GL)).embed ((F.map E).embed (D.decode t)) :=
      D.asSyntax.inducedLabel C.asSyntax I hs C.decodeSurj t
    have hcode := congrArg C.encode hlabel
    rw [C.decodeSpec] at hcode
    rw [←hn]
    exact hrec.trans ((congrArg (R.mapCode f) (D.decodeSpec t).symm).trans (he.trans hcode.symm))

#print axioms rawRecoderExact
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

