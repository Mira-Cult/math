import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralCollapseModel
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
namespace ClassicalBuchholz.GeneralObject
open Z3Source Z3Source.Diagram Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open ClassicalBuchholz.GeneralNumeric.ModelSyntax Padding Collapse
noncomputable section

/-- The literal accepted source formula for the actual PR padded index.
Its proof uses all named Henkin models at the indicated fixed sort. -/
theorem orderedStock {k : Nat} (hk : 2≤k) (p : PR 2) (v : PR 1)
    (h : ∀ M : Henkin k, Ordered p v ⟨k,hk,M⟩) :
    ∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[WO (formula (GeneralNumeric.pad p v))]⟩ :=
  noBadStock hk (GeneralNumeric.pad p v) fun M=>@paddedNoBad ⟨k,hk,M⟩ p v (h M).wf

/-- The actual same-sort collapse transformation. No externally supplied
well-foundedness of the output or raw term semantics is needed. -/
theorem collapseFromOrdered {B : Base} {p : PR 2} {v : PR 1}
    (o : Ordered p v B) (bottom : Nat) :
    Ordered (GeneralNumeric.collapsedRawCmp (GeneralNumeric.pad p v))
      (GeneralNumeric.collapsedValid (GeneralNumeric.pad p v) v bottom) B :=
  letI : TagInput (Q B) := paddedInput p v B
  letI : Compare.TagLaws B := paddedLaws p v o
  @collapseOrdered B (paddedInput p v B) (paddedLaws p v o) bottom

theorem collapseStock {k : Nat} (hk : 2≤k) (p : PR 2) (v : PR 1) (bottom : Nat)
    (h : ∀ M : Henkin k, Ordered p v ⟨k,hk,M⟩) :
    ∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[WO (formula
      (GeneralNumeric.collapsedCmp (GeneralNumeric.pad p v) v bottom))]⟩ :=
  orderedStock hk (GeneralNumeric.collapsedRawCmp (GeneralNumeric.pad p v))
    (GeneralNumeric.collapsedValid (GeneralNumeric.pad p v) v bottom)
    (fun M=>collapseFromOrdered (h M) bottom)

#print axioms orderedStock
#print axioms collapseFromOrdered
#print axioms collapseStock
end
end ClassicalBuchholz.GeneralObject
