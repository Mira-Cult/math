import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceQuantBind
import OriginalSeedRecoder.Transport.PortTransOps
import OriginalSeedRecoder.Transport.SourceShift
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

open View (quant hWk vWk vArrow)
variable {c f e A : M}

open View (interp depth neg qH hNeg hInterp hQuant wkInterp wkNeg)
open Checker (hasM substM pushM L R infer wfM)
variable {s l h : M}
open Quantifier

namespace Binder
variable {k g' D' : M}

theorem openedReindexed (u : Good a) (k : M) :
    opened (machine.shift (machine.shift a O O) O k) (variableN k) = machine.shift a Z k := by
  have h := View.Rename.crossOpen machine (machine.shift a O O) Z Z (variableN Z) k
  rw [addZ, freshShift, show machine.plug (machine.shift a O O) Z (variableN Z) = a from newestOpen u.1] at h
  exact h.symm

def inputPack (t l k a g' : M) :=
  cond t (callAt (variableN k) (fetchAt g' l) (fetchAt g' (S l)))
    (repeatAt (machine.shift a Z k) (variableN k) (fetchAt g' l))

theorem inputT (u : Good a) (h : height a ≤ₚ d) (slot : Var g l (quant t a))
    (H : ∀ i y, Var (ctxB t g) i y → Var g' i (machine.shift y Z k))
    (N : t = Z → Numeric D' (variableN k)) (L : width g = S l) :
    Proves nativeB v d D' g' (inputPack t l k a g') (inputUN t l (width g')) (machine.shift a Z k) := by
  rcases Checker.peel t with rfl|⟨i,rfl⟩
  · rw [ctxB,condZ] at H
    rw [inputPack,inputUN,condZ,condZ]
    let c := numeral (variableN (Z:M))
    have a0 := H _ _ (slot.next c)
    rw [View.wkQuant,←changeShift,View.chQuant,View.chUpRaise,show S (Z:M) = O from rfl,changeShift,View.quantZero] at a0
    have arg0 := Var.here (weak g) c
    rw [weakLength,L] at arg0
    have arg := H _ _ arg0
    unfold c at arg
    rw [←changeShift,View.chNumeral,changeShift,freshShift,←numOpen (N rfl).normal] at arg
    have r := Proves.apply (v:=v) (B:=nativeB) (d:=d) a0.get arg.get (N rfl)
    rw [openedReindexed u] at r
    exact r
  rw [ctxB,condS] at H
  rw [inputPack,inputUN,condS,condS]
  have z := H _ _ slot.poly
  rw [View.wkQuant,View.quantSucc,ageUni,←changeShift,changeUni,View.chUpRaise,show S (Z:M) = O from rfl] at z
  have movable : mobile O (machine.shift a O O) := mobileShift u.validity _ _
  rw [(changeLaws movable _).2.2,changeShift] at z
  have z0 := Proves.replayOne (v:=v) (d:=d) (D:=D') z.get (PA.normalVar k)
    (by rw [heightShift movable,heightShift u.validity];exact h) (mobileShift movable _ _)
  rw [openedReindexed u] at z0
  exact z0

def outputPack (t l a g x : M) := inputPack t l O a (PA.plus (ctxB t g) x)

theorem outputT (u : Good a) (h : height a ≤ₚ d) (slot : Var g l (quant t a))
    (L : width g = S l) (x : M) :
    Proves nativeB v d (consN O (ghostB t D)) (PA.plus (ctxB t g) x)
      (outputPack t l a g x) (outUN t) (wk a) := by
  have n : t = Z → Numeric (consN O (ghostB t D)) (variableN O) := by
    intro e
    subst t
    rw [ghostB,condZ]
    have z := numericWeak (numFresh D) O
    rw [wkVar] at z
    exact z
  have z := inputT (v:=v) (g':=PA.plus (ctxB t g) x) u h slot
    (fun _ _ e => e.next _) n L
  have z1 (a : M) : S a ⊖ₚ a = O := by
    rw [ltDiff (show a <ₚ S a from leR _),subSelf];rfl
  have z2 (a : M) : S (S a) ⊖ₚ a = lit 2 := by
    rw [ltDiff (show a <ₚ S (S a) from leStep _),subSS,z1];rfl
  have same : inputUN t l (width (PA.plus (ctxB t g) x)) = outUN t := by
    rw [widthPlus,ctxBWidth,L]
    rcases Checker.peel t with rfl|⟨i,rfl⟩ <;>
      simp only [inputUN,newLN,outUN,condZ,condS,useN,ago,subSS,z1,z2]
  rw [same] at z
  exact z

declare_model_quote qZInputPack for inputPack [a, b, c, d, e]

declare_model_quote qZOutputPack for outputPack [a, b, c, d, e]

#print axioms inputT
#print axioms outputT
end Binder
end Aperture.PRA.Finite.Expr.Plain
