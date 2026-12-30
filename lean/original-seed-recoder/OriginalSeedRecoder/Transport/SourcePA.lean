import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourcePASucc
import OriginalSeedRecoder.Transport.SourcePAView

/-! Unpadded certificates for all six PA-axiom leaves. The same raw
    payload supplies the proof marker, selector, and closed formula. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
open PA
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D g a b x y p q u w t : M}


open Aperture.Graded.PrimitiveDescent
open DescentReview

def paCert (g x : M) :=
  cond x (introA PA.Num PA.nonzero) (eqv x (lit 1) (introA PA.Num (introA PA.Num injAll))
    (eqv x (lit 2) (PA.addZero g) (eqv x (lit 3) (PA.addSucc g)
      (eqv x (lit 4) (mulZero g) (mulSucc g)))))

declare_model_quote qpaCert for paCert [a, b] at z

variable {e : M}

theorem pa (n : Clean g) (bound : lit 16 ≤ₚ d) (o : Var g Z token) (a : Checker.dataN 29 x = x) :
    Proves B v d D g (paCert g x) (arithN (width g) x) (View.interp e (Checker.choiceA x)) := by
  obtain ⟨i,hi,hx,hc⟩ := Checker.choices x a
  rw [hc,hx]
  change Proves _ _ _ _ _ _ _ (rF _ (Read.getAx i).formula)
  have ho : (O : M) = lit 1 := rfl
  obtain rfl|rfl|rfl|rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  all_goals
    simp only [paCert,arithN,ho,Exec.condLit,eqvLit,↓reduceIte,Read.getAx,Z3Source.PAAxiom.formula,
      fAll,fNot,fImp,fEq,nZero,nSucc,nAdd,nMul,n0,n1]
  · exact proveNZ bound n.1
  · exact proveInj bound n.1
  · exact proveAZ bound n.1 o
  · exact proveAS bound n.1 o
  · exact proveMZ bound n.1 o
  · exact proveMS bound n.1 o

#print axioms pa
#print axioms qpaCert
end Aperture.PRA.Finite.Expr.Plain
