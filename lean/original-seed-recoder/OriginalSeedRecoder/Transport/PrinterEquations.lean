import OriginalSeedRecoder.Transport.PrinterSelection

/-! Local equations for any verified traversal schema.
    No caller needs to provide its own clock bound. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]


namespace Schema
variable (c : Schema) {i j k a b y : M}

theorem output0 (h : at1 c.w.enter i = ret y) :
    c.output i = y := by
  exact complete (leaf h) (leZ _)

theorem output1 (ok : c.Valid M) (e : c.geometry.mode (c.syntaxN i) = O)
    (h : at1 c.w.enter i = req j k) (a : c.syntaxN j = c.geometry.L (c.syntaxN i))
    (b : at1 c.w.back (pairN k (c.output j)) = ret y) :
    c.output i = y := by
  have t := (c.every ok i Z).1
  rw [steps,c.geometry.oneChild ok.1 e,← a] at t
  exact complete (single h (c.every ok j (consN k Z)).2 b) t

theorem output2 (ok : c.Valid M) (e : c.geometry.mode (c.syntaxN i) ≠ Z)
    (f : c.geometry.mode (c.syntaxN i) ≠ O)
    (h : at1 c.w.enter i = req j k) (g : c.syntaxN j = c.geometry.L (c.syntaxN i))
    (r : at1 c.w.back (pairN k (c.output j)) = req a b)
    (l : c.syntaxN a = c.geometry.R (c.syntaxN i))
    (z : at1 c.w.back (pairN b (c.output a)) = ret y) :
    c.output i = y := by
  have t := (c.every ok i Z).1
  rw [steps,c.geometry.twoChildren ok.1 e f,← g,← l] at t
  exact complete (double h (c.every ok j (consN k Z)).2 r (c.every ok a (consN b Z)).2 z) t

#print axioms output2
end Schema
end Aperture.PRA.Finite.Printer