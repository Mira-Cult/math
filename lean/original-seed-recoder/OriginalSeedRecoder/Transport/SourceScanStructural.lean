import OriginalSeedRecoder.Transport.SourceScanRow

/-! Local scanner equations at literal proof tags 1–9. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open Checker (insertM)
open View (eH qH)

theorem scan1 (d p q : M) :
    rowN (nodeN (lit 1) d p q) =
    state (F (descN d)) (consN (descN d) Z) (consN (descN d) Z) := by
  source_scan_row d p q

theorem scan2 (d p q : M) :
    rowN (nodeN (lit 2) d p q) =
    state Z (consN dbot Z) Z := by
  source_scan_row d p q

theorem scan3 (d p q : M) :
    rowN (nodeN (lit 3) d p q) =
    state (costN p) (consN (descN d) (prior p)) (post p) := by
  source_scan_row d p q

theorem scan4 (d p q : M) :
    rowN (nodeN (lit 4) d p q) =
    state (costN p) (prior p) (consN (descN d) (post p)) := by
  source_scan_row d p q

theorem scan5 (d p q : M) :
    rowN (nodeN (lit 5) d p q) =
    state (costN p) (tail (prior p)) (post p) := by
  source_scan_row d p q

theorem scan6 (d p q : M) :
    rowN (nodeN (lit 6) d p q) =
    state (costN p) (prior p) (tail (post p)) := by
  source_scan_row d p q

theorem scan7 (d p q : M) :
    rowN (nodeN (lit 7) d p q) =
    state (costN p) (insertM d (head (prior p)) (tail (prior p))) (post p) := by
  source_scan_row d p q

theorem scan8 (d p q : M) :
    rowN (nodeN (lit 8) d p q) =
    state (costN p) (prior p) (insertM d (head (post p)) (tail (post p))) := by
  source_scan_row d p q

theorem scan9 (d p q : M) :
    rowN (nodeN (lit 9) d p q) =
    state (supN (F (descN d)) (supN (costN p) (costN q))) (prior p) (tail (post p)) := by
  source_scan_row d p q

#print axioms scan9
end Aperture.PRA.Finite.Expr.Plain
