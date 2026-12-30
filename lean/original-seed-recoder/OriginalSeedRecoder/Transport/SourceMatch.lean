import OriginalSeedRecoder.Transport.SourceMatchStructural
import OriginalSeedRecoder.Transport.SourceMatchLogical
import OriginalSeedRecoder.Transport.SourceMatchQuant

/-! Every accepted coded derivation, at any ambient context, yields
    exactly the whole inference sequent on the scanner side. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


theorem matchScan {c p : M} (v : Checker.Good c p) : Match c p := by
  refine Checker.byProof (fun k x _ => Match k x) matchTest
    (fun _ _ e => e) (fun _ _ e => e) Num.arg.snd.snd Num.arg.snd.snd ?_ c p Z v
  intro t k d x y _ lo hi h u w
  have g : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 := by omega
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact match1 h
  · exact match2 h
  · exact match3 h (u (by decide))
  · exact match4 h (u (by decide))
  · exact match5 h (u (by decide))
  · exact match6 h (u (by decide))
  · exact match7 h (u (by decide))
  · exact match8 h (u (by decide))
  · exact match9 h (u (by decide))
  · exact match10 h (u (by decide))
  · exact match11 h (u (by decide))
  · exact match12 h (u (by decide)) (w (by decide))
  · exact match13 h (u (by decide))
  · exact match14 h (u (by decide))
  · exact match15 h (u (by decide))
  · exact match16 h (u (by decide)) (w (by decide))
  · exact match17 h (u (by decide)) (w (by decide))
  · exact match18 h (u (by decide))
  · exact match19 h (u (by decide))
  · exact match20 h (u (by decide))
  · exact match21 h (u (by decide))
  · exact match22 h (u (by decide))
  · exact match23 h (u (by decide))
  · exact match24 h
  · exact match25 h
  · exact match26 h
  · exact match27 h
  · exact match28 h
  · exact match29 h

#print axioms matchScan
end Aperture.PRA.Finite.Expr.Plain
