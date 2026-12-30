import OriginalSeedRecoder.Transport.SourceFinish
import OriginalSeedRecoder.Transport.PortLeaf

/-! One and the same operation supplies both comprehension transport
and transport in the positive equality rule. There is no run-specific
assumption, even for an input with nonstandard grade. -/
namespace Aperture.PRA.Finite.Expr.Plain.Finish
open Bridge Graded.PrimitiveDescent DescentReview Object
variable {T : Operation}

theorem compBy (pos : Positive T) : Comprehension (part24 T) :=
  fun M _ _ => step24via T M (pos M).1 (pos M).2

theorem lawsBy (pos : Positive T) : Laws (dispatch29 (part24 T) T) :=
  complete (compBy pos) pos

theorem startsBy (pos : Positive T) :
    Data.Passage.Source Q.uniform Walk.buildCode (sourceRows (part24 T) T) :=
  starts (compBy pos) pos

theorem uniformBy (pos : Positive T) :
    Derives Object.plain [] (Data.Passage.conclusion Q.uniform Walk.buildCode) :=
  uniform (compBy pos) pos

theorem atGradeBy (pos : Positive T) (g : Nat) :
    Derives Object.plain [] (Data.Passage.fixedConclusion Q.uniform Walk.buildCode g) :=
  atGrade (compBy pos) pos g

theorem secondOrderBy (pos : Positive T) :
    Derives Object.plain [] (Data.Passage.fixedConclusion Q.uniform Walk.buildCode 0) :=
  atGradeBy pos 0

#print axioms lawsBy
#print axioms startsBy
#print axioms uniformBy
#print axioms atGradeBy
#print axioms secondOrderBy
end Aperture.PRA.Finite.Expr.Plain.Finish
