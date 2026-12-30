import OriginalSeedRecoder.Transport.SourceAxioms
import OriginalSeedRecoder.Transport.SourceStructure
import OriginalSeedRecoder.Transport.SourceCut
import OriginalSeedRecoder.Transport.SourceConnectNeg
import OriginalSeedRecoder.Transport.SourceConnectElim
import OriginalSeedRecoder.Transport.SourceConnectIntro
import OriginalSeedRecoder.Transport.SourceConnectSelect
import OriginalSeedRecoder.Transport.SourceConnectBoth
import OriginalSeedRecoder.Transport.SourceConnectCase
import OriginalSeedRecoder.Transport.SourceQuant
import OriginalSeedRecoder.Transport.SourceSchemata
import OriginalSeedRecoder.Transport.SourceInduction
import OriginalSeedRecoder.Transport.SourceReflexive
import OriginalSeedRecoder.Transport.SourceSubstCase
import OriginalSeedRecoder.Transport.ZeroPreservation

/-! Assemble the actual stock 29-rule source fold and the arithmetic
transition invariant. The two rule families still displayed separately
here concern comprehension and equality substitution. The checker sees
no auxiliary derivation or run certificate. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Graded.PrimitiveDescent DescentReview Object

namespace Finish

def dispatch29 (comp : Slice) (T : Operation) : Nat → Slice
  | 1 => part1
  | 2 => part2
  | 3 => part3
  | 4 => part4
  | 5 => part5
  | 6 => part6
  | 7 => part7
  | 8 => part8
  | 9 => part9
  | 10 => part10
  | 11 => part11
  | 12 => part12
  | 13 => part13
  | 14 => part14
  | 15 => part15
  | 16 => part16
  | 17 => part17
  | 18 => part18
  | 19 => part19
  | 20 => part20
  | 21 => part21
  | 22 => part22
  | 23 => part23
  | 24 => comp
  | 25 => part25
  | 26 => part26
  | 27 => part27
  | 28 => part28 T
  | 29 => part29
  | _ => part1

def Comprehension (comp : Slice) := ∀ (M : Type) [Ops M] [Model M], Step M 24 comp
def Positive (T : Operation) := ∀ (M : Type) [Ops M] [Model M], ReadsOperation T M ∧ SetCase T M

variable {comp : Slice} {T : Operation}

theorem complete (h24 : Comprehension comp) (pos : Positive T) : Laws (dispatch29 comp T) := by
  intro M _ _ t lo hi
  have finite : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨
      t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨
      t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨
      t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨
      t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 := by omega
  rcases finite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step1 M
  · exact step2 M
  · exact step3 M
  · exact step4 M
  · exact step5 M
  · exact step6 M
  · exact step7 M
  · exact step8 M
  · exact step9 M
  · exact step10 M
  · exact step11 M
  · exact step12 M
  · exact step13 M
  · exact step14 M
  · exact step15 M
  · exact step16 M
  · exact step17 M
  · exact step18 M
  · exact step19 M
  · exact step20 M
  · exact step21 M
  · exact step22 M
  · exact step23 M
  · exact h24 M
  · exact step25 M
  · exact step26 M
  · exact step27 M
  · exact step28via T M (pos M).1 (pos M).2
  · exact step29 M

def sourceRows (comp : Slice) (T : Operation) :=
  printed (certificate (dispatch29 comp T))

theorem starts (h24 : Comprehension comp) (pos : Positive T) :
    Data.Passage.Source Q.uniform Walk.buildCode (sourceRows comp T) :=
  convertBuild (buildsBy (complete h24 pos))

theorem uniform (h24 : Comprehension comp) (pos : Positive T) :
    Derives Object.plain [] (Data.Passage.conclusion Q.uniform Walk.buildCode) :=
  Data.descentFromSource (starts h24 pos)

theorem atGrade (h24 : Comprehension comp) (pos : Positive T) (g : Nat) :
    Derives Object.plain [] (Data.Passage.fixedConclusion Q.uniform Walk.buildCode g) :=
  Data.fixedFromSource (starts h24 pos) g

theorem secondOrder (h24 : Comprehension comp) (pos : Positive T) :
    Derives Object.plain [] (Data.Passage.fixedConclusion Q.uniform Walk.buildCode 0) :=
  atGrade h24 pos 0

#print axioms complete
#print axioms starts
#print axioms uniform
#print axioms atGrade
#print axioms secondOrder
end Finish
end Aperture.PRA.Finite.Expr.Plain
