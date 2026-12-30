import OriginalSeedRecoder.Transport.SourceMatchDef

namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Checker (infer L R output)
variable {M : Type} [Ops M] [Model M]

/-- A checked actual inference output and the actual scanner state determine
the two precise local stream-equality obligations. -/
theorem matchStreams {c p m l r x y : M}
    (out : pairN l r = P (infer c p)) (scan : rowN p = state m x y) :
    Match c p ↔ x = mapped l ∧ y = mapped r := by
  rw [matchOutput out,beforeEq scan,afterEq scan]

open Lean Parser.Tactic in
macro "match_row " tag:num c:term:max d:term:max p:term:max q:term:max ok:term:max
    " as " pat:rcasesPat " using_output " out:term:max extra:simpArgs : tactic => do
  let `(simpArgs| [$extras,*]) := extra | Lean.Macro.throwUnsupported
  let t := tag.getNat
  if t < 1 || 29 < t then Lean.Macro.throwError "invalid Stock rule tag"
  let rule := mkIdent (Name.str `Aperture.PRA.Finite.Checker ("rule"++toString t))
  let scan := mkIdent (Name.str `Aperture.PRA.Finite.Expr.Plain ("scan"++toString t))
  `(tactic| rcases ($rule $c $d $p $q _).mp (pos ($ok).2).symm with $pat:rcasesPat <;>
    rw [matchStreams $out ($scan $d $p $q)] <;> simp only [$extras,*])

#print axioms matchStreams
end Aperture.PRA.Finite.Expr.Plain
