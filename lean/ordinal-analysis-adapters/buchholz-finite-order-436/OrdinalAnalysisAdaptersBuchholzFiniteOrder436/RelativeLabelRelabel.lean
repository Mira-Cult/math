import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeLabelRealization
import OrdinalAnalysisAdaptersBuchholzMathlib436.UFunctor
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace ClassicalBuchholz.RelativeWordHost
open ParameterFreeReaders.Buchholz.Relative
open Aperture.Batch
open OrdinalAnalysis OrdinalAnalysis.BuchholzTail
open FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open ClassicalBuchholz.DecoratedWordNumeric.Host (A1)

theorem decodeLabelEncode (n : Nat) (o : Option (Word Nat)) (h : ∀ w,o=some w→positive w) :
    decodeLabel (labelCode n o)=(n,o) := by
  unfold decodeLabel labelCode
  rw [pairNat,decoded]
  cases o with
  | none=>rfl
  | some w=>
    simp only [optionCode,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rw [readCode w (h w rfl)]

def mapUCode (f : Nat→Nat) (t : Nat) : Nat :=
  let d:=decodeLabel t
  labelCode d.1 (d.2.map (map f))

theorem mapUCodeExact {K L : Codes} {G : Host.Grammar K} {H : Host.Grammar L}
    (E : RelationalEmbedding (A1 K G) (A1 L H)) (f : Nat→Nat) (u : ULabel K G)
    (hf : ∀ a∈u.support,f a.val=(E.embed a).val) :
    mapUCode f (encodeU K G u)=encodeU L H (mapU E u) := by
  unfold mapUCode encodeU
  rw [decodeLabelEncode _ _ (rawLabelPositive K G u)]
  rcases u with ⟨n,hn,d,hd⟩
  cases d with
  | none=>rfl
  | some w=>
    change labelCode n (some (map f (map Subtype.val w)))=
      labelCode n (some (map Subtype.val (map E.embed w)))
    apply congrArg (fun w=>labelCode n (some w))
    have h1 := map_comp (fun a : (A1 K G).Carrier=>a.val) f w
    have h2 := map_comp E.embed (fun a : (A1 L H).Carrier=>a.val) w
    exact h1.symm.trans ((map_congr_support w hf).trans h2)

#print axioms mapUCodeExact
end ClassicalBuchholz.RelativeWordHost

