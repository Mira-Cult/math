import OriginalSeedRecoder.Transport.SourceDecorate
import OriginalSeedRecoder.Transport.OmegaChannels
import OriginalSeedRecoder.Transport.ReviewChildren

/-! Interface to the arithmetic comparison proof. The source checker and
    printer here are the *literal* PR symbols from the two earlier drafts.
    Only a certificate for the undecorated source-fold output remains
    as an argument. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent DescentReview

def nativeB : Backend := ⟨Expr.actual,Expr.W⟩

def printed (raw : PR 1) :=
  decorate (F Walk.buildCode) (F (G (G Walk.buildCode))) raw

theorem printedE (raw : PR 1) (x : M) :
    let s := at1 Walk.buildCode x
    at1 (printed raw) x = decorate (F s) (F (G (G s))) (at1 raw x) := by
  simp only [printed,omega_quote]

def Admissible (r : PR 1) (x : M) :=
  let v := F x
  let p := G x
  Has nativeB v (widthN v p) Z (consN token Z) (bodyN v p) bot (at1 r x)

def Builds (r : PR 1) := ∀ (U : Type) [Ops U] [Model U], ∀ x : U,
   at1 DescentReview.Q.uniform x = O → Admissible r x

theorem convertBuild {raw : PR 1} (h : Builds raw) :
    ∀ (U : Type) [Ops U] [Model U], ∀ x : U, at1 DescentReview.Q.uniform x = O →
      let s := at1 Walk.buildCode x
      F (G s) = F x ∧ Typed Expr.actual (F s) Z (consN token Z) (G (G s)) bot
        (at1 (printed raw) x) ∧ BodyOK Expr.W (F x) (G (G s)) := by
  intro U _ _ x hx
  have e := h _ x hx
  unfold Admissible at e
  have k := Plain.actual e
  rw [printedE]
  simp only [pair_decode] at k
  exact k

#print axioms printedE
#print axioms convertBuild
end Aperture.PRA.Finite.Expr.Plain
