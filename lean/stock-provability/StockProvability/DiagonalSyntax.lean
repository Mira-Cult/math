import StockProvability.NumeralCode
import StockProvability.ModelTransfer

/-! Literal source syntax for the diagonal lemma, using the original
primitive-recursive formula substitution checker and numerical
term codes. This module does not assume the checker is a proof search
procedure. -/
namespace StockProvability.DiagonalSyntax
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names
open Aperture.Graded.PrimitiveDescent
open Aperture.Code (E unary constant one two pair consCode inc eqIf)
open StockProvability.Logic StockProvability.Checker
open StockProvability.NumeralCode
noncomputable section

def diagonalCode : PR 1 :=
  DescentReview.Q.subst (constant 0) (constant 0) (pair .zero numeralCode) (.proj 0)

theorem diagonalCodeExact (a : Fm) :
    unary diagonalCode (Walk.form a) =
      Walk.form (fill 0 (Aperture.Names.numeral (Walk.form a)) a) := by
  unfold diagonalCode
  apply DescentReview.Q.subst_ok (t:=.nat) (k:=0)
  · rw [Aperture.Code.constEq]; rfl
  · exact Aperture.Code.constEq _ _
  · rw [Aperture.Code.pairEq,numeralCodeExact]; rfl
  · rfl

def checkerByCode (g : Nat) : PR 2 :=
  eqIf (one (DescentReview.Q.check (constant g) Walk.arg) (.proj 0))
    (inc (pair .zero (inc (pair (.proj 1) .zero)))) (constant 1) .zero

def noAcceptTemplate (p : PR 2) (x : NumTm) : Fm :=
  .all .nat (.neg (represent p
    (terms (.var 0) (terms (x.lift 0) Fin.elim0)) (.succ .zero)))

def bodyTemplate (q : PR 1) (p : PR 2) (x : NumTm) : Fm :=
  .ex .nat (.and (represent q (terms (x.lift 0) Fin.elim0) (.var 0))
    (noAcceptTemplate p (.var 0)))

def noAcceptAt (g : Nat) := noAcceptTemplate (checkerByCode g)
def body (g : Nat) := bodyTemplate diagonalCode (checkerByCode g)
def d (g : Nat) : Nat := Walk.form (body g (.var 0))

theorem fillNoAcceptTemplate (p : PR 2) (x u : NumTm) (j : Nat) :
    fill j u (noAcceptTemplate p x)=noAcceptTemplate p (slot j u x) := by
  unfold noAcceptTemplate
  rw [fillNat]
  change (Fm.all .nat (.neg (fill (j+1) (u.lift 0) (represent p _ _)))) = _
  rw [fillRep,termsMap,termsMap,first,raised]
  have e : (fun i : Fin 0 => slot (j+1) (u.lift 0) (Fin.elim0 i))=Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [e]
  rfl

theorem fillBodyTemplate (q : PR 1) (p : PR 2) (x u : NumTm) (j : Nat) :
    fill j u (bodyTemplate q p x)=bodyTemplate q p (slot j u x) := by
  unfold bodyTemplate
  change (Fm.ex .nat (.and
    (fill (j+1) (u.lift 0) (represent q _ _)) (fill (j+1) (u.lift 0) (noAcceptTemplate p (.var 0))))) = _
  rw [fillRep,termsMap,raised,first,fillNoAcceptTemplate,first]
  have e : (fun i : Fin 0 => slot (j+1) (u.lift 0) (Fin.elim0 i))=Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [e]

theorem fillBody (g : Nat) (x u : NumTm) (j : Nat) :
    fill j u (body g x)=body g (slot j u x) :=
  fillBodyTemplate _ _ _ _ _

theorem numeralOK (n r : Nat) : TermOK r (Aperture.Names.numeral n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem bodyTemplateWf (g n : Nat) (q : PR 1) (p : PR 2) :
    (bodyTemplate q p (Aperture.Names.numeral n)).wf (Ctx.empty (g+2))=true := by
  have P : Plane (bodyTemplate q p (Aperture.Names.numeral n)) := by
    unfold bodyTemplate noAcceptTemplate
    exact Plane.some (Plane.both (Plane.represented _ _ _)
      (Plane.every (fun n r t => Plane.represented _ _ _ n r t)))
  refine (P 0 0 (List.replicate g 0)).trans ?_
  change FormOK 0 0 (bodyTemplate q p (Aperture.Names.numeral n))
  change FormOK 1 0 (.and (represent q _ _) (noAcceptTemplate p (.var 0)))
  apply Aperture.Formula.both
  · apply representOK
    · intro i; cases i using Fin.cases with
      | zero => exact shiftOK (numeralOK n 0) 1
      | succ i => exact Fin.elim0 i
    · exact varOK (by decide)
  · change FormOK 2 0 (.neg (represent p _ _))
    change FormOK 2 0 (represent p _ _)
    apply representOK
    · intro i; cases i using Fin.cases with
      | zero => exact varOK (by decide)
      | succ i => cases i using Fin.cases with
        | zero => exact varOK (by decide)
        | succ i => exact Fin.elim0 i
    · rfl

theorem bodyWf (g n : Nat) : (body g (Aperture.Names.numeral n)).wf (Ctx.empty (g+2))=true :=
  bodyTemplateWf _ _ _ _

def G (g : Nat) : Sentence (g+2) :=
  ⟨body g (Aperture.Names.numeral (d g)),bodyWf _ _⟩

theorem slotZero (x : NumTm) : slot 0 x (.var 0)=x := rfl

theorem codeG (g : Nat) : unary diagonalCode (d g)=Walk.form (G g).form := by
  calc
    unary diagonalCode (d g) = Walk.form (fill 0 (Aperture.Names.numeral (d g)) (body g (.var 0))) :=
      diagonalCodeExact (body g (.var 0))
    _ = Walk.form (body g (Aperture.Names.numeral (d g))) := by
      rw [fillBody]
      rw [slotZero]
    _ = Walk.form (G g).form := rfl

#print axioms codeG
#print axioms bodyWf
end
end StockProvability.DiagonalSyntax
