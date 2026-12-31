import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinClockCombined
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeNumericCompare
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.FullObject.Compare
open Aperture.PRA (at2 at3)
noncomputable section
variable {B : Base}

/-- Literal PR interpretation of the exact source-visible argument language.
The incoming PR3 comparator takes a packed finite base table and two names.
The exactness laws hold in the arbitrary Henkin quotient, not just N. -/
structure NumericInterpretation (L : Parameter B) where
  supportCode : PR 2
  validCode : PR 3→PR 2
  beforeCode : PR 3→PR 3
  supportExact : ∀ a t,L.support a t↔at2 supportCode a t=Aperture.PRA.O
  supportBound : ∀ a t,L.support a t→a<t
  validExact : ∀ r H p,RelativeCompare.LinearBase (BaseRel (B:=B) H)→
    (∀ a b,BaseRel H a b↔at3 r p a b=Aperture.PRA.O)→
    ∀ t,L.valid H t↔at2 (validCode r) p t=Aperture.PRA.O
  beforeExact : ∀ r H p,RelativeCompare.LinearBase (BaseRel (B:=B) H)→
    (∀ a b,BaseRel H a b↔at3 r p a b=Aperture.PRA.O)→
    ∀ a b,L.before H a b↔at3 (beforeCode r) p a b=Aperture.PRA.O
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

