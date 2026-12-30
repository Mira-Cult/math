import OriginalSeedRecoder.Transport.SourceMatchRow
import OriginalSeedRecoder.Transport.SourceScanStructural

/-! At tags 1–9 the scan reads exactly the two inferred streams. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Checker (infer L R output)

theorem match1 {c d p q : M} (ok : Checker.Good c (nodeN (lit 1) d p q))
    : Match c (nodeN (lit 1) d p q) := by
  match_row 1 c d p q ok as ⟨_,r⟩ using_output r [mapS,mapZ,and_self]

theorem match2 {c d p q : M} (ok : Checker.Good c (nodeN (lit 2) d p q))
    : Match c (nodeN (lit 2) d p q) := by
  match_row 2 c d p q ok as r using_output r [mapS,mapZ,descZero,and_self]

theorem match3 {c d p q : M} (ok : Checker.Good c (nodeN (lit 3) d p q))
    (h : Match c p) : Match c (nodeN (lit 3) d p q) := by
  match_row 3 c d p q ok as ⟨_,_,r⟩ using_output r [h.1,h.2,mapS,and_self]

theorem match4 {c d p q : M} (ok : Checker.Good c (nodeN (lit 4) d p q))
    (h : Match c p) : Match c (nodeN (lit 4) d p q) := by
  match_row 4 c d p q ok as ⟨_,_,r⟩ using_output r [h.1,h.2,mapS,and_self]

theorem match5 {c d p q : M} (ok : Checker.Good c (nodeN (lit 5) d p q))
    (h : Match c p) : Match c (nodeN (lit 5) d p q) := by
  match_row 5 c d p q ok as ⟨_,_,_,_,r⟩ using_output r [h.1,h.2,tailMap,and_self]

theorem match6 {c d p q : M} (ok : Checker.Good c (nodeN (lit 6) d p q))
    (h : Match c p) : Match c (nodeN (lit 6) d p q) := by
  match_row 6 c d p q ok as ⟨_,_,_,_,r⟩ using_output r [h.1,h.2,tailMap,and_self]

theorem match7 {c d p q : M} (ok : Checker.Good c (nodeN (lit 7) d p q))
    (h : Match c p) : Match c (nodeN (lit 7) d p q) := by
  match_row 7 c d p q ok as ⟨_,n,_,r⟩ using_output r [h.1,h.2,headMap n,tailMap,mapInsert,and_self]

theorem match8 {c d p q : M} (ok : Checker.Good c (nodeN (lit 8) d p q))
    (h : Match c p) : Match c (nodeN (lit 8) d p q) := by
  match_row 8 c d p q ok as ⟨_,n,_,r⟩ using_output r [h.1,h.2,headMap n,tailMap,mapInsert,and_self]

theorem match9 {c d p q : M} (ok : Checker.Good c (nodeN (lit 9) d p q))
    (h : Match c p) : Match c (nodeN (lit 9) d p q) := by
  match_row 9 c d p q ok as ⟨_,_,_,_,_,_,_,u,_,r⟩ using_output r [h.1,h.2,tailMap,u,and_self]

#print axioms match9
end Aperture.PRA.Finite.Expr.Plain
