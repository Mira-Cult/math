import OriginalSeedRecoder.Arithmetic.PRARecode
import OriginalSeedRecoder.Arithmetic.PRADerivation

/-!
Static specialization inside PRA. The two recognizers need not be definitionally
equal; the proof works for *every* numerical input, including invalid words.
-/
namespace Aperture.PRA
open Bridge Code Graded Graded.PrimitiveDescent.Encoded Levels Object

namespace Specialize
variable {M : Type} [Ops M] [Model M]

theorem sameValid' (g : Nat) (v : M) :
    at1 Wide.literalValid (pairN (lit g) (S v)) =
      at1 (Wide.legalCode g) (S v) := by
  rw [← decode v]; exact sameValid _ _ _

theorem sameProgram (g : Nat) (v w : M) :
    at2 Wide.literal (pairN (lit g) (S v)) (pairN (lit g) (S w)) =
      at2 (Wide.program g) (S v) (S w) := by
  have cw := cancel (lit g) (S v) (S w)
  unfold consN at cw
  unfold at2 Wide.literal Wide.program
  simp only [pra_eval,pra_exec,sameValid',comparePair,cw]
  rfl

theorem same (g : Nat) (y x : M) :
    at3 cmp (lit g) y x = at2 (Widths.bare g) y x := by
  have h (q : M) : at1 (inc (.proj 0)) q = S q := by
    unfold at1; rw [incE,Equations.proj];rfl
  unfold at3 at2 cmp Widths.bare Widths.fork Omega.key Omega.along
  simp only [pra_exec,pra_eval,sameProgram,h]

def literal (g : Nat) := Tm.one (constant g) .zero

theorem literalAt (ν : Nat → M) (g : Nat) : (literal g).val ν = lit g := by
  rw [literal,Tm.valOne,at1,constE]

def matrix (g : Nat) :=
  Fm.eq (.three cmp (literal g) (.var 1) (.var 0))
    (.two (Widths.bare g) (.var 1) (.var 0))

theorem derivation (g : Nat) : Derives plain [] (matrix g) := by
  apply complete
  intro M o m _ ν _
  rw [matrix,Fm.holds,Tm.valThree,Tm.valTwo,literalAt]
  exact same g _ _

#print axioms derivation
end Specialize

namespace Joint
variable (p : Joint)

/-- The grade g is fixed at the meta level; equality to that numeral is
    tested in the premise. The comparison is the literal historical one. -/
def fixedConclusion (g : Nat) :=
  let f := compose fixed p.build
  let n := Tm.var 1
  Fm.imp p.accepted (.imp (.eq (.one first (.var 0)) (Specialize.literal g))
    (yes (.two (Widths.bare g) (.two f n.succ (.var 0)) (.two f n (.var 0)))))

theorem toFixed {A : Theory} (h : Derives A [] p.conclusion) (g : Nat) :
    Derives A [] (p.fixedConclusion g) := by
  apply complete
  intro M o m a ν v
  have hd := (p.readConclusion ν).mp (sound h a ν v)
  simp only [fixedConclusion,Fm.holds,accepted,readYes,Tm.valOne,Tm.valTwo,Tm.valSucc,
    Tm.val,Specialize.literalAt]
  intro q e
  rw [← Specialize.same,← e]
  exact (hd q).1

theorem fixedDerivation (g : Nat) : Derives p.rules [] (p.fixedConclusion g) :=
  p.toFixed p.derivation g

#print axioms fixedDerivation
end Joint
end Aperture.PRA
