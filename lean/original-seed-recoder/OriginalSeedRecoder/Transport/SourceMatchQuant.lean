import OriginalSeedRecoder.Transport.SourceMatchRow
import OriginalSeedRecoder.Transport.SourceScanQuant

/-! At tags 20–29 the scan reads exactly the two inferred streams. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Checker (infer L R output)

theorem match20 {c d p q : M} (ok : Checker.Good c (nodeN (lit 20) d p q))
    (h : Match c p) : Match c (nodeN (lit 20) d p q) := by
  match_row 20 c d p q ok as ⟨_,_,_,_,r⟩ using_output r [h.1,h.2,tailMap,mapS,descAll,and_self]

theorem match21 {c d p q : M} (ok : Checker.Good c (nodeN (lit 21) d p q))
    (h : Match (Checker.pushM c (F d)) p) : Match c (nodeN (lit 21) d p q) := by
  match_row 21 c d p q ok as ⟨_,j,r⟩ using_output r [h.1,h.2,j,L,R,output,predS,fstPair,sndPair,mapMove,mapS,descAll,tailCons,and_self]

theorem match22 {c d p q : M} (ok : Checker.Good c (nodeN (lit 22) d p q))
    (h : Match c p) : Match c (nodeN (lit 22) d p q) := by
  match_row 22 c d p q ok as ⟨_,_,_,_,r⟩ using_output r [h.1,h.2,tailMap,mapS,descEx,and_self]

theorem match23 {c d p q : M} (ok : Checker.Good c (nodeN (lit 23) d p q))
    (h : Match (Checker.pushM c (F d)) p) : Match c (nodeN (lit 23) d p q) := by
  match_row 23 c d p q ok as ⟨_,j,r⟩ using_output r [h.1,h.2,j,L,R,output,predS,fstPair,sndPair,mapMove,mapS,descEx,tailCons,and_self]

theorem match24 {c d p q : M} (ok : Checker.Good c (nodeN (lit 24) d p q))
    : Match c (nodeN (lit 24) d p q) := by
  match_row 24 c d p q ok as ⟨_,r⟩ using_output r [mapS,mapZ,and_self]

theorem match25 {c d p q : M} (ok : Checker.Good c (nodeN (lit 25) d p q))
    : Match c (nodeN (lit 25) d p q) := by
  match_row 25 c d p q ok as ⟨_,r⟩ using_output r [mapS,mapZ,and_self]

theorem match26 {c d p q : M} (ok : Checker.Good c (nodeN (lit 26) d p q))
    : Match c (nodeN (lit 26) d p q) := by
  match_row 26 c d p q ok as ⟨_,r⟩ using_output r [mapS,mapZ,and_self]

theorem match27 {c d p q : M} (ok : Checker.Good c (nodeN (lit 27) d p q))
    : Match c (nodeN (lit 27) d p q) := by
  match_row 27 c d p q ok as ⟨_,r⟩ using_output r [mapS,mapZ,Checker.equality,descEq,and_self]

theorem match28 {c d p q : M} (ok : Checker.Good c (nodeN (lit 28) d p q))
    : Match c (nodeN (lit 28) d p q) := by
  match_row 28 c d p q ok as ⟨_,r⟩ using_output r [mapS,mapZ,Checker.equality,descEq,descSub,and_self]

theorem match29 {c d p q : M} (ok : Checker.Good c (nodeN (lit 29) d p q))
    : Match c (nodeN (lit 29) d p q) := by
  match_row 29 c d p q ok as ⟨_,r⟩ using_output r [mapS,mapZ,descPA d ((Checker.shape (t:=29) (by decide) (by decide) d p q).mp ok.1).1,and_self]

#print axioms match29
end Aperture.PRA.Finite.Expr.Plain
