import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourcePAEquation

/-! Two successor rules. The literal `injN` requests the previous
    assumption twice. We transport both slots rather than introducing
    a weakening oracle. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
namespace PA
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D g a b x y p q u w t : M}


def prev (a : M) := box a (varN O) (varCert O)
theorem previous (a b g : M) :
    Proves B v d D (plus (plus g a) b) (prev (wk (wk a))) (varN O) (wk (wk a)) := by
  rw [plus,plus,weakCons,prev,boxIff]
  refine ⟨rfl,rfl,Plain.here ?_⟩
  rw [At,inBounds,widthCons,widthCons,O,slotS,slotZ]
  exact ⟨leSucc (leSucc (leZ _)),rfl⟩

theorem ceilNeg (u w : M) (sz : lit 16 ≤ₚ d) :
    height (neg (wk (wk (eqt u w)))) ≤ₚ d := by
  rw [wkEq,wkEq,hNeg (vEqt ..),hEqt]; exact leTrans (leStep _) (size2 sz)

theorem abstractNeg (t : Proves B v d (consN O D) (plus g a) u p bot)
    (n : Neat g) (x : valid a) (w : height (neg a) ≤ₚ d) :
    Proves B v d D g (lamAt a u) (bindN p) (neg a) := by
  apply Proves.lam (b:=bot) _ n x vBot w
  rw [wkBot]; exact t

def nonzeroEq : M := eqt (sn firstX) niZero
def nonzero : M := lamAt (double nonzeroEq) <|
    appAt (last (wk (double nonzeroEq))) <| lamAt (wk nonzeroEq) <|
    castAt bot (cvt x2 niZero Z Z) (last (wk (wk nonzeroEq)))

theorem nzCast (D g : M) :
    Cast (consN O (consN O (consN O D))) g (wk (wk nonzeroEq)) bot (cvt x2 niZero Z Z) := by
  simp only [nonzeroEq,wkEq,wkSn,niZero,wkNum0,firstX,wkv]
  exact cvtIff.mpr ⟨nv2 D,numLit ..,.inl (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩

theorem nonzeroBody (sz : lit 16 ≤ₚ d) :
    Proves B v d (consN O D) (moreN g) nonzero stabR (neg (double nonzeroEq)) := by
  have val : valid (nonzeroEq:M) := vEqt ..
  have s1 : height (neg (wk (nonzeroEq : M))) ≤ₚ d := by
    rw [nonzeroEq,wkEq,hNeg (vEqt ..),hEqt];exact leTrans (leStep _) (size2 sz)
  have s2 : height (neg (double (nonzeroEq : M))) ≤ₚ d := by
    rw [hNeg (vDouble val),hDouble val,nonzeroEq,hEqt];exact size3 sz
  let r := plus (moreN g) (double nonzeroEq)
  have t : Proves B v d (consN O (consN O D)) r (last (wk (double nonzeroEq)))
      (varN Z) (double (wk nonzeroEq)) := by
    rw [← wkDouble];exact newest .. 
  apply abstractNeg _ (numN g) (vDouble val) s2
  apply Proves.app t _ (nNeg (machine.normalShift ..)) normalBot
  apply abstractNeg _ (plusNeat ..) (vWk val) s1
  exact (newest _ _).cvt (nzCast D _)

theorem proveNZ (sz : lit 16 ≤ₚ d) (n : Neat g) :
    Proves B v d D g (introA Num nonzero) (bindN stabR) (quant Z (neg (double nonzeroEq))) := by
  have m : height (quant Z (neg (double (nonzeroEq : M)))) ≤ₚ d := by
    rw [nonzeroEq,hQuant,hNeg (vDouble (vEqt ..)),hDouble (vEqt ..),hEqt,qH,condZ,supLeft (show S (S (S Z)) ≤ₚ (lit 3:M) from leR _)]
    exact size4 sz
  exact nIntro n (vNeg (vDouble (vEqt ..))) m (nonzeroBody sz)

def prem : M := eqt (sn secondX) (sn firstX)
def concl : M := eqt secondX firstX
def lift3 (a : M) := wk (wk (wk a))
def d5 (D : M) := consN O (consN O (consN O (consN O (consN O D))))
def injCastCode : M := cvt (variableN (lit 4)) (variableN (lit 3)) Z Z

theorem injCast (D g : M) :
    Cast (d5 D) g (lift3 prem) (lift3 concl) injCastCode := by
  have a : Numeric (d5 D) (variableN (lit 4)) := by
    apply Expr.numVar
    change slot (S (S (S (S Z)))) (d5 D) = _
    rw [d5,slotS,slotS,slotS,slotS,slotZ]
  have b : Numeric (d5 D) (variableN (lit 3)) := by
    apply Expr.numVar
    change slot (S (S (S Z))) (d5 D) = _
    rw [d5,slotS,slotS,slotS,slotZ]
  simp only [lift3,prem,concl,wkEq,wkSn,firstX,secondX,wkv]
  exact cvtIff.mpr ⟨a,b,.inl (.inr (.inl ⟨rfl,rfl⟩))⟩

def injCore : M := appAt (prev (wk (wk (neg (wk concl)))))
    (castAt (lift3 concl) injCastCode (last (lift3 prem)))
def injBody : M := appAt (prev (wk (wk (double prem)))) (lamAt (wk (wk prem)) injCore)
def injAll : M := lamAt (double prem) (lamAt (neg (wk concl)) injBody)

theorem injUse (g : M) :
    Proves B v d (d5 D) (plus (plus g (neg (wk concl))) (wk (wk prem))) injCore
      (feedN (varN O) (varN Z)) bot := by
  have a : Proves B v d (d5 D) (plus (plus g (neg (wk concl))) (wk (wk prem)))
       (prev (wk (wk (neg (wk concl))))) (varN O) (neg (wk (wk (wk concl)))) := by
    rw [←wkNeg (wk (wk concl)),←wkNeg (wk concl)];exact previous ..
  exact a.app ((newest _ _).cvt (injCast D _)) (machine.normalShift ..) normalBot

theorem injRecover (sz : lit 16 ≤ₚ d) :
    Proves B v d (consN O (consN O (consN O (consN O D))))
     (plus (plus g (double prem)) (neg (wk concl))) injBody
      (feedN (varN O) (bindN (feedN (varN O) (varN Z)))) bot := by
  have a : Proves B v d (consN O (consN O (consN O (consN O D))))
      (plus (plus g (double prem)) (neg (wk concl)))
      (prev (wk (wk (double prem)))) (varN O) (double (wk (wk prem))) := by
    rw [←wkDouble,←wkDouble];exact previous ..
  apply Proves.app a _ (nNeg (machine.normalShift ..)) normalBot
  exact abstractNeg (injUse _) (plusNeat ..) (vWk (vWk (vEqt ..))) (ceilNeg _ _ sz)

def injF : M := arr (double prem) (double concl)

theorem injV : valid (injF : M) := vArr (vDouble (vEqt ..)) (vDouble (vEqt ..))
theorem injH : height (injF : M) = lit 3 := by
  rw [injF,prem,concl,hArr (vDouble (vEqt ..)) (vDouble (vEqt ..)),hDouble (vEqt ..),
    hDouble (vEqt ..),hEqt,hEqt,supSame]
  rfl

theorem proveInj (sz : lit 16 ≤ₚ d) (n : Neat g) :
    Proves B v d D g (introA Num (introA Num injAll)) injN (quant Z (quant Z injF)) := by
  have h : height (quant Z (injF : M)) = lit 4 := by
    rw [hQuant,injH,qH,condZ,supSame];rfl
  have h₂ : height (quant Z (quant Z (injF : M))) ≤ₚ d := by
    rw [hQuant,h,qH,condZ,supRight (show lit 3 ≤ₚ (lit 4:M) from leStep _)]
    exact size5 sz
  have h₁ : height (quant Z (injF : M)) ≤ₚ d := by rw [h];exact size4 sz
  have u : height (injF : M) ≤ₚ d := by rw [injH];exact size3 sz
  have z : height (double (wk (concl : M))) ≤ₚ d := by
    rw [concl,wkEq,hDouble (vEqt ..),hEqt];exact size2 sz
  apply nIntro n (vQuant _ injV) h₂
  apply nIntro (numN g) injV h₁
  apply Proves.lam (a:=double prem) (b:=double concl) _ (numN ..)
    (vDouble (vEqt ..)) (vDouble (vEqt ..)) u
  rw [wkDouble concl]
  exact abstractNeg (injRecover sz) (plusNeat ..) (vNeg (vWk (vEqt ..))) z

declare_model_quote qprev for prev [a] at z
declare_model_quote qnonzeroEq for nonzeroEq [] at z
declare_model_quote qnonzero for nonzero [] at z
declare_model_quote qprem for prem [] at z
declare_model_quote qconcl for concl [] at z
declare_model_quote qlift3 for lift3 [a] at z
declare_model_quote qinjCastCode for injCastCode [] at z
declare_model_quote qinjCore for injCore [] at z
declare_model_quote qinjBody for injBody [] at z
declare_model_quote qinjAll for injAll [] at z

#print axioms proveNZ
#print axioms proveInj
end PA
end Aperture.PRA.Finite.Expr.Plain
