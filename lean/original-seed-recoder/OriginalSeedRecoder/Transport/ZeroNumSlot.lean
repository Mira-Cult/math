import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroNumBase
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

/-! Literal argument slots are sufficient to certify all the small numeric
templates. The variable head, unlike the source context, counts from zero. -/

def digitPort (i a : M) := box a (varN i) (varCert i)

theorem portT (h : At i g a) : Proves nativeB v d D g (digitPort i a) (varN i) a :=
  boxIff.mpr ⟨rfl,rfl,here h⟩

theorem slotHere (g a : M) : At Z (consN a g) a := by
  rw [At,inBounds,widthCons,slotZ]
  exact ⟨leSucc (leZ _),rfl⟩

theorem slotNext (h : At i g a) (b : M) : At (S i) (consN b (weak g)) (wk a) := by
  have u := inWeak h
  rw [At,inBounds,widthCons,slotS]
  exact ⟨leSucc u.1,u.2⟩

theorem slotRaise (h : At i g (numeral a)) :
    At i (lift (weak g)) (numeral (wk a)) := by
  have u := inLift (inWeak h)
  rw [wkNumeral,ageNumeral] at u
  exact u

theorem smallArg {j k : Nat} (m : j ≤ k) (t : lit k ≤ₚ d) : lit j ≤ₚ d := by
  have h : (lit j : M) ≤ₚ lit k := by
    clear t
    induction m with
    | refl => exact leR _
    | @step k _ ih => exact leTrans ih (leStep (lit k))
  exact leTrans h t

theorem cleanWeak (g a : M) : Neat (consN (wk a) (weak g)) := by
  apply neatIff.mpr
  intro i h
  rw [widthCons,weakLength] at h
  rcases casesZS i with rfl|⟨j,rfl⟩
  · rw [slotZ];exact machine.normalShift ..
  · rw [slotS,slotWeak (lePred h)];exact machine.normalShift ..

def selfAt (a : M) := lamAt a (digitPort Z (wk a))

theorem selfT (ne : Neat g) (u : valid a) (r : height a <ₚ d) :
    Proves nativeB v d D g (selfAt a) ident (arr a a) := by
  refine Proves.lam (portT (slotHere ..)) ne u u ?_
  rw [hArr u u,supEq];exact r

def zPack : M :=
  introU (lamAt (testStep (variableN Z)) (selfAt (wk (atNum (variableN Z) (number Z)))))

theorem zProves (ok : Clean g) (k : lit 3 ≤ₚ d) :
    Proves nativeB v d D g zPack zeroN (numeral (number Z)) := by
  rw [numTemplate,wkLit]
  refine Proves.bindU ?_ ok (vTemplate ..) (by rw [heightUni,hTemplate];exact k)
  refine Proves.lam ?_ ok.weaker.raised.1 (vStep _)
    (vArr (vAtNum ..) (vAtNum ..))
    (by rw [show arr (testStep (variableN Z)) (arr (atNum (variableN Z) (number Z))
      (atNum (variableN Z) (number Z))) = (template (variableN Z) (number Z) : M) from rfl,
      hTemplate];exact smallArg (by decide) k)
  rw [wkArr]
  exact selfT (cleanWeak ..) (View.vWk (vAtNum ..)) (by
    rw [View.hWk (vAtNum ..),hAtNum];exact smallArg (j:=1) (by decide) k)

theorem replayNum (h : machine.normal i) (m : machine.normal n)
    (k : lit 2 ≤ₚ d) (x : Proves nativeB v d D g u p (numeral i)) :
    Proves nativeB v d D g (repeatAt (template n i) n u) (replayN p) (template n i) := by
  rw [numTemplate] at x
  refine x.move m ?_
  rw [openNum h m]
  apply actualMoves.mpr
  have a := movingFlip (movingGap (z:=O) (vTemplate n i) (by rw [hTemplate];exact k))
  rw [ageTemplate,Exec.flip,condZ] at a
  exact a

declare_model_quote qZport for digitPort [a, b]

declare_model_quote qZselfAt for selfAt [a]

declare_model_quote qZzPack for zPack []

#print axioms zProves
#print axioms replayNum
end Aperture.PRA.Finite.Expr.Plain
