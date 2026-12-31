import OrdinalAnalysisAdaptersBuchholzMathlib436.RelativePsiNormal
set_option autoImplicit false
universe u
namespace ClassicalBuchholz.RelativeInterpretation
open Ordinal Order ClassicalBuchholz ParameterFreeReaders.Buchholz.Relative
open scoped Ordinal
variable {X : Type u} {r : X→X→Prop}
noncomputable section
variable (L : LowEmbedding X r)

theorem lexNatOrdWF : WellFounded (Prod.Lex (fun a b : Nat=>a<b) (fun a b : Ord=>a<b)) := by
  apply WellFounded.intro
  rintro ⟨n,a⟩
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih=>
    induction a using WellFoundedLT.induction with
    | ind a ia=>
      constructor
      rintro ⟨k,b⟩ h
      cases h with
      | left _ _ h=>exact ih k h b
      | right _ h=>exact ia b h

def labelOrd (l : Label r) : Nat×Ord :=
  (l.tag,match l.data with | none=>0 | some w=>relValue l.n L w)

theorem labelOrdStrict {a b : Label r} (h : a.before b) :
    Prod.Lex (fun a b : Nat=>a<b) (fun a b : Ord=>a<b) (labelOrd L a) (labelOrd L b) := by
  rcases h with h|⟨hn,w,u,hw,hu,h⟩
  · exact .left _ _ h
  · have ht : a.tag=b.tag := by simp [Label.tag,hn,hw,hu]
    have hv : relValue a.n L w<relValue b.n L u := by
      rw [hn]
      exact relSemanticLT _ L (relNormalOfLegal _ L (hn ▸ a.valid w hw))
        (relNormalOfLegal _ L (b.valid u hu)) h
    unfold labelOrd
    rw [ht,hw,hu]
    exact .right _ hv

include L in
theorem U_WF : WellFounded (Label.before : Label r→Label r→Prop) :=
  Subrelation.wf (fun h=>labelOrdStrict L h) (InvImage.wf (labelOrd L) lexNatOrdWF)

#print axioms U_WF
end
end ClassicalBuchholz.RelativeInterpretation
