import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortCast
import OriginalSeedRecoder.Transport.SourceGood

/-! Use a conversion at the inner equality binder and apply the shifted continuation at age one. All certificates are computations on numerical arguments. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open View (arr neg double wkNeg wkDouble vEqt hEqt hNeg hWk hDouble vNeg vBot)
namespace ByEquality

variable {B : Backend} {v d D g a i j x y : M}

def local1 (g a y : M) := PA.plus g (neg (opened a y))
def core (g a x y j : M) :=
  let r := localG g a x y
  appAt (variableAt r O) (castAt (shift2 (opened a y)) (through a x y) (fetchAt r j))
def inner (g a x y j : M) := lamAt (wk (eqt x y)) (core g a x y j)
def packet (g a x y i j : M) :=
  lamAt (neg (opened a y)) (appAt (fetchAt (local1 g a y) i) (inner g a x y j))

theorem older (g a x y : M) :
    At O (localG g a x y) (neg (shift2 (opened a y))) := by
  have h : At Z (local1 g a y) (wk (neg (opened a y))) := by
    rw [At,inBounds,local1,PA.plus,widthCons,slotZ];exact ⟨leSucc (leZ _),rfl⟩
  have l := inWeak h
  change At (S Z) (consN (wk (wk (eqt x y))) (weak (local1 g a y))) _
  rw [At,inBounds,widthCons,slotS,shift2,←wkNeg,←wkNeg]
  exact ⟨leSucc l.1,l.2⟩

theorem coreProof (u : Numeric D x) (w : Numeric D y) (z : Var g j (opened a x)) :
    Proves B v d (consN O (consN O D)) (localG g a x y) (core g a x y j)
      (feedN (varN O) (useN (S (S (width g))) j)) bot := by
  have y0 : Var (localG g a x y) j (shift2 (opened a x)) := (z.next _).next _
  have len : width (localG g a x y) = S (S (width g)) := by
    rw [localG,PA.plus,widthCons,weakLength,PA.plus,widthCons,weakLength]
  unfold core
  rw [← len]
  exact (atI (older g a x y)).app (y0.get.cvt (transportCast u w a g))
    (machine.normalShift ..) PA.normalBot

theorem innerProof (bound : lit 16 ≤ₚ d) (u : Numeric D x) (w : Numeric D y)
    (z : Var g j (opened a x)) :
    Proves B v d (consN O D) (local1 g a y) (inner g a x y j)
      (bindN (feedN (varN O) (useN (S (S (width g))) j))) (neg (wk (eqt x y))) := by
  refine Proves.lam (a:=wk (eqt x y)) (b:=bot) ?_ (PA.plusNeat _ _)
    (View.vWk (vEqt ..)) vBot ?_
  · rw [PA.wkBot];exact coreProof u w z
  · change height (neg (wk (eqt x y))) ≤ₚ d
    rw [hNeg (View.vWk (vEqt ..)),hWk (vEqt ..),hEqt]
    exact leTrans (leStep _) (PA.size2 bound)

theorem transportJ (ok : Clean g) (bound : lit 16 ≤ₚ d)
    (u : Numeric D x) (w : Numeric D y)
    (size : height (double (opened a y)) ≤ₚ d) (good : Good (opened a y))
    (h : Var g i (double (eqt x y))) (z : Var g j (opened a x)) :
    Proves B v d D g (packet g a x y i j)
      (bindN (feedN (useN (S (width g)) i) (bindN (feedN (varN O) (useN (S (S (width g))) j)))))
      (double (opened a y)) := by
  refine Proves.lam (a:=neg (opened a y)) (b:=bot) ?_ ok.1 good.neg.validity vBot size
  rw [PA.wkBot]
  have h1 : Var (local1 g a y) i (wk (double (eqt x y))) := h.next _
  rw [wkDouble] at h1
  have len : width (local1 g a y) = S (width g) := by rw [local1,PA.plus,widthCons,weakLength]
  have r := (h1.get (B:=B) (D:=consN O D) (v:=v) (d:=d)).app
    (innerProof bound u w z) (View.nNeg (machine.normalShift ..)) PA.normalBot
  rw [len] at r;exact r


declare_model_quote qLocal1 for local1 [g, a, y]

declare_model_quote qCore for core [g, a, x, y, j]

declare_model_quote qInner for inner [g, a, x, y, j]

declare_model_quote qPacket for packet [g, a, x, y, i, j]

#print axioms transportJ
end ByEquality
end Aperture.PRA.Finite.Expr.Plain
