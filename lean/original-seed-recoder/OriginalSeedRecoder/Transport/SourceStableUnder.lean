import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStableArrow
import OriginalSeedRecoder.Transport.SourceReplay
import OriginalSeedRecoder.Transport.OmegaIterator
import OriginalSeedRecoder.Transport.OmegaCardShift
import OriginalSeedRecoder.Transport.OmegaAgeLogic

/-! A quantifier opened at its newest variable. Under each of the two
    intervening lambdas the variable and the stored family both move. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
namespace Stable
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t : M}


def under (a : M) := machine.shift a O O
def three (a : M) := under (under (under a))
def fresh : M := variableN (lit 2)

theorem vUnder (u : valid a) : valid (under a) := mobileShift u ..
theorem vThree (u : valid a) : valid (three a) := vUnder (vUnder (vUnder u))
theorem hUnder (u : valid a) : height (under a) = height a := heightShift u ..
theorem hThree (u : valid a) : height (three a) = height a :=
  (hUnder (vUnder (vUnder u))).trans ((hUnder (vUnder u)).trans (hUnder u))
theorem nUnder (a : M) : machine.normal (under a) := machine.normalShift ..
theorem Room.under (h : Room a d) (u : valid a) : Room (Stable.under a) d := by
  unfold Room; rw [hUnder u];exact h

theorem wkOpened (a i : M) : wk (opened a i) = opened (under a) (wk i) := by
  have h := View.Rename.crossOpen machine a Z Z i O
  rw [addZ] at h;exact h
theorem reopen (h : machine.normal a) : opened (three a) fresh = twice a := by
  have k := newestOpen h
  change opened (under a) (variableN Z) = a at k
  have t := congrArg twice k
  simp only [twice,wkOpened,PA.wkv] at t
  exact t

theorem quantBody (s : M) (a : M) : height a ≤ₚ height (quant s a) := by
  rcases casesZS s with rfl | ⟨j,rfl⟩
  · rw [quantZero,heightArrow];exact leTrans (supLe.mp (leR _)).2 (leStep _)
  · rw [quantSucc,heightUni];exact leStep _

theorem Room.body (k : Room (quant s a) d) : Room a d := k.mono (quantBody ..)

theorem underQuant (s a : M) : wk (quant s a) = quant s (under a) := wkQuant ..
theorem lastAs (g : M) (h : t = a) :
    Proves B v d D (consN t g) (last a) (varN Z) a := by rw [h];exact newest ..
theorem prevAs (g b : M) (h : wk t = a) :
    Proves B v d D (consN b (weak (consN t g))) (prev a) (varN O) a := by
  rw [weakCons,h,PA.prev,boxIff]
  refine ⟨rfl,rfl,Plain.here ?_⟩
  rw [At,inBounds,widthCons,widthCons,O,slotS,slotZ]
  exact ⟨leSucc (leSucc (leZ _)),rfl⟩

theorem thirdAs (g b u : M) (h : twice t = a) :
    Proves B v d D (consN u (weak (consN b (weak (consN t g)))))
      (third a) (varN (lit 2)) a := by
  rw [weakCons,weakCons,weakCons,←h,third,boxIff]
  refine ⟨rfl,rfl,Plain.here ?_⟩
  rw [At,inBounds,widthCons,widthCons,widthCons]
  change S (S (S Z)) ≤ₚ _ ∧ slot (S (S Z)) _ = _
  rw [slotS,slotS,slotZ]
  exact ⟨leSucc (leSucc (leSucc (leZ _))),rfl⟩

declare_model_quote qunder for under [a] at z
declare_model_quote qthree for three [a] at z
declare_model_quote qfresh for fresh [] at z

#print axioms reopen
end Stable
end Aperture.PRA.Finite.Expr.Plain
