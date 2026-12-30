import OriginalSeedRecoder.Transport.SourceScanRow

/-! Local scanner equations at literal proof tags 20–29. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open Checker (insertM)
open View (eH qH)

theorem scan20 (d p q : M) :
    rowN (nodeN (lit 20) d p q) =
    state (supN (qH (F d) (F (descN (F (G d))))) (costN p)) (consN (dall (F d) (descN (F (G d)))) (tail (prior p))) (post p) := by
  source_scan_row d p q

theorem scan21 (d p q : M) :
    rowN (nodeN (lit 21) d p q) =
    state (supN (qH (F d) (F (descN (F (G d))))) (costN p)) (prior p) (consN (dall (F d) (descN (F (G d)))) (tail (post p))) := by
  source_scan_row d p q

theorem scan22 (d p q : M) :
    rowN (nodeN (lit 22) d p q) =
    state (supN (qH (F d) (F (descN (F (G d))))) (costN p)) (prior p) (consN (dex (F d) (descN (F (G d)))) (tail (post p))) := by
  source_scan_row d p q

theorem scan23 (d p q : M) :
    rowN (nodeN (lit 23) d p q) =
    state (supN (qH (F d) (F (descN (F (G d))))) (costN p)) (consN (dex (F d) (descN (F (G d)))) (tail (prior p))) (post p) := by
  source_scan_row d p q

theorem scan24 (d p q : M) :
    rowN (nodeN (lit 24) d p q) =
    state (supN (eH (F d)) (F (descN (G d)))) Z (consN (descN (Checker.comprehension (F d) (G d))) Z) := by
  source_scan_row d p q

theorem scan25 (d p q : M) :
    rowN (nodeN (lit 25) d p q) =
    state (eH (S d)) Z (consN (descN (Checker.extension d)) Z) := by
  source_scan_row d p q

theorem scan26 (d p q : M) :
    rowN (nodeN (lit 26) d p q) =
    state (F (descN d)) Z (consN (descN (Checker.inductionFm d)) Z) := by
  source_scan_row d p q

theorem scan27 (d p q : M) :
    rowN (nodeN (lit 27) d p q) =
    state (eH (F d)) Z (consN (deq (F d)) Z) := by
  source_scan_row d p q

theorem scan28 (d p q : M) :
    rowN (nodeN (lit 28) d p q) =
    state (supN (eH (F d)) (F (descN (G (G (G d)))))) (consN (deq (F d)) (consN (descN (G (G (G d)))) Z)) (consN (descN (G (G (G d)))) Z) := by
  source_scan_row d p q

theorem scan29 (d p q : M) :
    rowN (nodeN (lit 29) d p q) =
    state Z Z (consN (dPA d) Z) := by
  source_scan_row d p q

#print axioms scan29
end Aperture.PRA.Finite.Expr.Plain
