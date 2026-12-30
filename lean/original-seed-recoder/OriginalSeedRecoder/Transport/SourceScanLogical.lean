import OriginalSeedRecoder.Transport.SourceScanRow

/-! Local scanner equations at literal proof tags 10–19. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open Checker (insertM)
open View (eH qH)

theorem scan10 (d p q : M) :
    rowN (nodeN (lit 10) d p q) =
    state (costN p) (consN (dneg (head (post p))) (prior p)) (tail (post p)) := by
  source_scan_row d p q

theorem scan11 (d p q : M) :
    rowN (nodeN (lit 11) d p q) =
    state (supN (F (head (prior p))) (costN p)) (tail (prior p)) (consN (dneg (head (prior p))) (post p)) := by
  source_scan_row d p q

theorem scan12 (d p q : M) :
    rowN (nodeN (lit 12) d p q) =
    state (supN (supN (F (head (post p))) (F (head (prior q)))) (supN (costN p) (costN q))) (consN (dimp (head (post p)) (head (prior q))) (prior p)) (tail (post p)) := by
  source_scan_row d p q

theorem scan13 (d p q : M) :
    rowN (nodeN (lit 13) d p q) =
    state (supN (supN (F (head (prior p))) (F (head (post p)))) (costN p)) (tail (prior p)) (consN (dimp (head (prior p)) (head (post p))) (tail (post p))) := by
  source_scan_row d p q

theorem scan14 (d p q : M) :
    rowN (nodeN (lit 14) d p q) =
    state (supN (supN (F (head (prior p))) (F (descN d))) (costN p)) (consN (dand (head (prior p)) (descN d)) (tail (prior p))) (post p) := by
  source_scan_row d p q

theorem scan15 (d p q : M) :
    rowN (nodeN (lit 15) d p q) =
    state (supN (supN (F (head (prior p))) (F (descN d))) (costN p)) (consN (dand (descN d) (head (prior p))) (tail (prior p))) (post p) := by
  source_scan_row d p q

theorem scan16 (d p q : M) :
    rowN (nodeN (lit 16) d p q) =
    state (supN (supN (F (head (post p))) (F (head (post q)))) (supN (costN p) (costN q))) (prior p) (consN (dand (head (post p)) (head (post q))) (tail (post p))) := by
  source_scan_row d p q

theorem scan17 (d p q : M) :
    rowN (nodeN (lit 17) d p q) =
    state (supN (supN (F (head (prior p))) (F (head (prior q)))) (supN (costN p) (costN q))) (consN (dor (head (prior p)) (head (prior q))) (tail (prior p))) (post p) := by
  source_scan_row d p q

theorem scan18 (d p q : M) :
    rowN (nodeN (lit 18) d p q) =
    state (supN (supN (F (head (post p))) (F (descN d))) (costN p)) (prior p) (consN (dor (head (post p)) (descN d)) (tail (post p))) := by
  source_scan_row d p q

theorem scan19 (d p q : M) :
    rowN (nodeN (lit 19) d p q) =
    state (supN (supN (F (head (post p))) (F (descN d))) (costN p)) (prior p) (consN (dor (descN d) (head (post p))) (tail (post p))) := by
  source_scan_row d p q

#print axioms scan19
end Aperture.PRA.Finite.Expr.Plain
