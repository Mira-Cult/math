import OriginalSeedRecoder.Transport.SourceMatchRow
import OriginalSeedRecoder.Transport.SourceScanLogical

/-! At tags 10–19 the scan reads exactly the two inferred streams. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Checker (infer L R output)

theorem match10 {c d p q : M} (ok : Checker.Good c (nodeN (lit 10) d p q))
    (h : Match c p) : Match c (nodeN (lit 10) d p q) := by
  match_row 10 c d p q ok as ⟨_,n,r⟩ using_output r [h.1,h.2,headMap n,tailMap,mapS,descNeg,and_self]

theorem match11 {c d p q : M} (ok : Checker.Good c (nodeN (lit 11) d p q))
    (h : Match c p) : Match c (nodeN (lit 11) d p q) := by
  match_row 11 c d p q ok as ⟨_,n,r⟩ using_output r [h.1,h.2,headMap n,tailMap,mapS,descNeg,and_self]

theorem match12 {c d p q : M} (ok : Checker.Good c (nodeN (lit 12) d p q))
    (h : Match c p) (k : Match c q) : Match c (nodeN (lit 12) d p q) := by
  match_row 12 c d p q ok as ⟨_,_,n,m,u,_,r⟩ using_output r [h.1,h.2,k.1,headMap n,headMap m,tailMap,mapS,descImp,u,and_self]

theorem match13 {c d p q : M} (ok : Checker.Good c (nodeN (lit 13) d p q))
    (h : Match c p) : Match c (nodeN (lit 13) d p q) := by
  match_row 13 c d p q ok as ⟨_,n,m,r⟩ using_output r [h.1,h.2,headMap n,headMap m,tailMap,mapS,descImp,and_self]

theorem match14 {c d p q : M} (ok : Checker.Good c (nodeN (lit 14) d p q))
    (h : Match c p) : Match c (nodeN (lit 14) d p q) := by
  match_row 14 c d p q ok as ⟨_,_,n,r⟩ using_output r [h.1,h.2,headMap n,tailMap,mapS,descAnd,and_self]

theorem match15 {c d p q : M} (ok : Checker.Good c (nodeN (lit 15) d p q))
    (h : Match c p) : Match c (nodeN (lit 15) d p q) := by
  match_row 15 c d p q ok as ⟨_,_,n,r⟩ using_output r [h.1,h.2,headMap n,tailMap,mapS,descAnd,and_self]

theorem match16 {c d p q : M} (ok : Checker.Good c (nodeN (lit 16) d p q))
    (h : Match c p) (k : Match c q) : Match c (nodeN (lit 16) d p q) := by
  match_row 16 c d p q ok as ⟨_,_,n,m,_,_,r⟩ using_output r [h.1,h.2,k.2,headMap n,headMap m,tailMap,mapS,descAnd,and_self]

theorem match17 {c d p q : M} (ok : Checker.Good c (nodeN (lit 17) d p q))
    (h : Match c p) (k : Match c q) : Match c (nodeN (lit 17) d p q) := by
  match_row 17 c d p q ok as ⟨_,_,n,m,_,_,r⟩ using_output r [h.1,h.2,k.1,headMap n,headMap m,tailMap,mapS,descOr,and_self]

theorem match18 {c d p q : M} (ok : Checker.Good c (nodeN (lit 18) d p q))
    (h : Match c p) : Match c (nodeN (lit 18) d p q) := by
  match_row 18 c d p q ok as ⟨_,_,n,r⟩ using_output r [h.1,h.2,headMap n,tailMap,mapS,descOr,and_self]

theorem match19 {c d p q : M} (ok : Checker.Good c (nodeN (lit 19) d p q))
    (h : Match c p) : Match c (nodeN (lit 19) d p q) := by
  match_row 19 c d p q ok as ⟨_,_,n,r⟩ using_output r [h.1,h.2,headMap n,tailMap,mapS,descOr,and_self]

#print axioms match19
end Aperture.PRA.Finite.Expr.Plain
