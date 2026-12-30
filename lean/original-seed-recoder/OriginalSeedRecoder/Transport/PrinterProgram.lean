import OriginalSeedRecoder.Transport.PrinterBuilders

/-! The private program traversal disregards the two cached fields.
    Only the application case recursively prints two program children. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit leOrLt litInjective)


def progProfile : Profile where
  arity :=
    let t := left (right (right arg))
    chooseZero t .zero (eqIf t (constant 2) (constant 2) (constant 1))
  left :=
    let t := left (right (right arg))
    let v := right (right (right arg))
    eqIf t (constant 2) (left v) (eqIf t (constant 3) (left v) v)
  right :=
    eqIf (left (right (right arg))) (constant 2) (right (right (right (right arg)))) .zero

def tagP (x : M) := F (G (G x))
def bodyP (x : M) := G (G (G x))

theorem progArity (x : M) : progProfile.mode x =
    cond (tagP x) Z (eqv (tagP x) (lit 2) (lit 2) O) := by
  simp only [Profile.mode,progProfile,tagP,at1,eqvE,pra_eval];rfl
theorem progLeft (x : M) : progProfile.L x =
    eqv (tagP x) (lit 2) (F (bodyP x)) (eqv (tagP x) (lit 3) (F (bodyP x)) (bodyP x)) := by
  simp only [Profile.L,progProfile,tagP,bodyP,at1,eqvE,pra_eval]
theorem progRight (x : M) : progProfile.R x =
    eqv (tagP x) (lit 2) (G (bodyP x)) Z := by
  simp only [Profile.R,progProfile,tagP,bodyP,at1,eqvE,pra_eval]

theorem progSafe : progProfile.Safe M := by
  intro x e
  rw [progArity] at e
  have h : tagP x ≠ Z := by intro u;rw [u,condZ] at e;exact e rfl
  have k : O ≤ₚ tagP x := by rw [←pos h];exact leSucc (leZ _)
  apply leTrans _ (fieldR _)
  apply leTrans _ (fieldR _)
  apply leTrans _ (strictData k)
  rw [progLeft,progRight]
  by_cases a : tagP x = lit 2
  · rw [eqvHit _ _ a,eqvHit _ _ a];exact leSucc (pairedSum _)
  rw [eqvMiss _ _ a,eqvMiss _ _ a,addZ]
  by_cases b : tagP x = lit 3
  · rw [eqvHit _ _ b];exact leSucc (fieldL _)
  · rw [eqvMiss _ _ b];exact leR _

def progs : Schema := ⟨printProg,right (right arg),progProfile⟩
def regN (d n p : M) := pairN d (pairN n p)
theorem syntaxP (i : M) : progs.syntaxN i = G (G i) := by
  simp only [Schema.syntaxN,progs,at1,pra_eval]

theorem syntaxReg (d n p : M) : progs.syntaxN (regN d n p) = p := by
  rw [syntaxP,regN,sndPair,sndPair]
theorem outputP (d n p : M) : progs.output (regN d n p) = ticketN d n p := by
  rw [Schema.output,syntaxReg];rfl

#print axioms progSafe
end Aperture.PRA.Finite.Printer