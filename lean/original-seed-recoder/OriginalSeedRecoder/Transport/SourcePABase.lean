import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourcePacketCode
import OriginalSeedRecoder.Transport.SourceNumerals
import OriginalSeedRecoder.Transport.OmegaInterp
import OriginalSeedRecoder.Transport.OmegaMemHeight

/-! Model-uniform PA leaves. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
namespace PA
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D g a b x y p q u w t : M}

def Num : M := numeral (variableN Z)
def plus (g a : M) := consN (wk a) (weak g)
def moreN (g : M) := consN Num (weak g)

theorem normalBot : machine.normal (bot : M) := (chNormal _).mp (chBot _)
theorem wkBot : wk (bot : M) = bot := by rw [← chRaise,chBot]
theorem wkToken : wk (token : M) = token := by rw [← chRaise,token,changeRigid,chNumber]
theorem normalEq (h : Numeric D x) (k : Numeric D y) :
    machine.normal (eqt x y) := by
  rw [← chNormal,chEqt,(chNormal _).mpr h.normal,(chNormal _).mpr k.normal]

theorem normalVar (j : M) : machine.normal (variableN j) := by
  change machine.shift (variableN j) Z Z = _
  rw [machine.shiftVar,cutoff,Exec.large (leZ _),addZ]

theorem wkv (j : M) : wk (variableN j) = variableN (S j) := by
  change machine.shift (variableN j) Z O = _
  rw [machine.shiftVar,cutoff,Exec.large (leZ _),O,addS,addZ]
theorem wkEq (x y : M) : wk (eqt x y) = eqt (wk x) (wk y) := by
  rw [← chRaise,chEqt,chRaise,chRaise]
theorem wkNum0 : wk (number (Z:M)) = number Z := machine.shiftNum ..
theorem wkSn (x : M) : wk (sn x) = sn (wk x) := by rw [← chRaise,chSn,chRaise]
theorem wkSum (x y : M) : wk (sum x y) = sum (wk x) (wk y) := by
  rw [← chRaise,chSum,chRaise,chRaise]
theorem wkTimes (x y : M) : wk (times x y) = times (wk x) (wk y) := by
  rw [← chRaise,chTimes,chRaise,chRaise]

theorem addVar (h : Var g Z token) (a : M) : Var (consN a (weak g)) Z token := by
  have r := h.next a; rw [wkToken] at r;exact r

theorem tidy (g : M) (e : machine.normal a) : Neat (consN a (weak g)) := by
  apply neatIff.mpr
  intro i lt
  rw [widthCons,weakLength] at lt
  rcases casesZS i with rfl | ⟨j,rfl⟩
  · rw [slotZ];exact e
  · rw [slotS,slotWeak (lePred lt)]
    exact machine.normalShift .. 

theorem numN (g : M) : Neat (moreN g) :=
  tidy g (nNumeral (normalVar Z))

theorem plusNeat (g : M) (a : M) : Neat (plus g a) :=
  tidy g (machine.normalShift ..)

theorem nIntro (n : Neat g) (u : valid a) (w : height (quant Z a) ≤ₚ d)
    (t : Proves B v d (consN O D) (moreN g) p q a) :
    Proves B v d D g (introA Num p) (bindN q) (quant Z a) := by
  rw [quantZero] at w ⊢
  exact t.bindA n (vNumeral _) u w

def last (a : M) := box a (varN Z) (varCert Z)

theorem newest (a g : M) : Proves B v d D (consN a g) (last a) (varN Z) a := by
  rw [last,boxIff]
  refine ⟨rfl,rfl,Plain.here ?_⟩
  rw [At,inBounds,widthCons,slotZ]
  exact ⟨leSucc (leZ _),rfl⟩

theorem size2 (h : lit 16 ≤ₚ d) : S (S Z) ≤ₚ d :=
  leTrans (Exec.ltLit (show 1 < 16 by decide)) h
theorem size3 (h : lit 16 ≤ₚ d) : S (S (S Z)) ≤ₚ d :=
  leTrans (Exec.ltLit (show 2 < 16 by decide)) h
theorem size4 (h : lit 16 ≤ₚ d) : S (S (S (S Z))) ≤ₚ d :=
  leTrans (Exec.ltLit (show 3 < 16 by decide)) h
theorem size5 (h : lit 16 ≤ₚ d) : S (S (S (S (S Z)))) ≤ₚ d :=
  leTrans (Exec.ltLit (show 4 < 16 by decide)) h

/-- An eta body using an actual zero-slot continuation. -/
def eta (a u : M) := lamAt (neg a) (appAt (last (wk (neg a))) u)
theorem etaProves (ok : Neat g) (validA : valid a)
    (size : height (double a) ≤ₚ d)
    (h : Proves B v d (consN O D) (plus g (neg a)) u p (wk a)) :
    Proves B v d D g (eta a u) (bindN (feedN (varN Z) p)) (double a) := by
  rw [eta]
  refine Proves.lam (a:=neg a) (b:=bot) ?_ ok (vNeg validA) vBot size
  rw [wkBot]
  have m := newest (B:=B) (v:=v) (d:=d) (D:=consN O D) (wk (neg a)) (weak g)
  have m' : Proves B v d (consN O D) (plus g (neg a)) (last (wk (neg a))) (varN Z)
      (neg (wk a)) := by rw [← wkNeg];exact m
  exact m'.app h (machine.normalShift ..) normalBot

def revRefl (a : M) := cvt a (number Z) Z Z
theorem reflexive (h : Numeric D a) : Cast D g token (eqt a a) (revRefl a) :=
  cvtIff.mpr ⟨h,numLit ..,Or.inr (.inl ⟨rfl,rfl⟩)⟩

def certEq (g x y i : M) := eta (eqt x y) <|
  castAt (wk (eqt x y)) i <|
    castAt (eqt (wk y) (wk y)) (revRefl (wk y)) (fetchAt (plus g (neg (eqt x y))) Z)

theorem byEq (h : lit 16 ≤ₚ d) (n : Neat g) (v0 : Var g Z token)
    (yN : Numeric (consN O D) (wk y))
    (e : Cast (consN O D) (plus g (neg (eqt x y))) (eqt (wk y) (wk y)) (wk (eqt x y)) t) :
    Proves B v d D g (certEq g x y t) (outerN (width g)) (double (eqt x y)) := by
  have k : Var (plus g (neg (eqt x y))) Z token := addVar v0 _
  have base := (k.get (B:=B) (v:=v) (d:=d) (D:=consN O D)).cvt (reflexive yN)
  have size : height (double (eqt x y)) ≤ₚ d := by
    rw [hDouble (vEqt ..),hEqt];exact size2 h
  have r := etaProves n (vEqt x y) size (base.cvt e)
  simp only [plus,widthCons,weakLength] at r
  exact r

/-- The context in the equation rule binds one new de Bruijn variable:
    open the first coordinate, not the already weakened right coordinate. -/
def bindEq (a : M) := eqt (variableN Z) (wk a)
theorem bindEqAt (h : Numeric D x) (t : Numeric D y) :
    opened (bindEq y) x = eqt x y := by
  have ox : opened (variableN Z) x = x := by
    rw [opened,machine.plugV,machine.substEq]
    exact h.normal
  have oy := openedWk y x t.normal
  unfold opened at ox oy ⊢
  unfold bindEq
  rw [← changePlug,chEqt,changePlug,changePlug,ox,oy]

@[omega_quote] theorem qNum (u : M) : at1 Num u = Num := by simp only [Num,omega_quote]
@[omega_quote] theorem qMoreN (a : PR 1) (u : M) :
    at1 (moreN a) u = moreN (at1 a u) := by simp only [moreN,omega_quote]
@[omega_quote] theorem qPlus (a b : PR 1) (u : M) :
    at1 (plus a b) u = plus (at1 a u) (at1 b u) := by simp only [plus,omega_quote]
@[omega_quote] theorem qLast (a : PR 1) (u : M) :
    at1 (last a) u = last (at1 a u) := by simp only [last,omega_quote]
@[omega_quote] theorem qEta (a b : PR 1) (u : M) :
    at1 (eta a b) u = eta (at1 a u) (at1 b u) := by simp only [eta,omega_quote]
@[omega_quote] theorem qRevRefl (a : PR 1) (u : M) :
    at1 (revRefl a) u = revRefl (at1 a u) := by simp only [revRefl,omega_quote]
@[omega_quote] theorem qBindEq (a : PR 1) (u : M) :
    at1 (bindEq a) u = bindEq (at1 a u) := by simp only [bindEq,omega_quote]
declare_model_quote qCertEq for certEq [a, b, c, q]

#print axioms byEq
#print axioms bindEqAt
end PA
end Aperture.PRA.Finite.Expr.Plain
