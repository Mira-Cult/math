import FiniteOrderCollapsing.PRA.LazyPRAModelCoding
import FiniteOrderCollapsing.Numeric.LazyPRCompare
import PRALogic.Completeness
namespace FiniteTrace.LazyPRCompare
attribute [local instance] Classical.propDecidable
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open FiniteTrace.LazyNumeric (numPRE)
variable {M : Type} [Ops M] [Model M]

def initM (l r : M) := pairN Z (pairN l r)
def doneM (i : Nat) : M := pairN (lit i) Z

theorem stepFrozenM (st fields : M) (h : st≠Z) :
    at1 comparisonStep (pairN st fields)=pairN st fields := by
  unfold at1 comparisonStep
  simp only [oneE,fE,Equations.proj,push,Fin.cases_zero,fstPair,chooseE,condNZ h]

theorem stepNilL (r : M) : at1 comparisonStep (initM Z r)=doneM 2 := by
  unfold at1 comparisonStep initM doneM
  simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,chooseE,condZ,pairE,incE,Equations.zero,lit]

theorem stepNilR (l : M) : at1 comparisonStep (initM l Z)=doneM 2 := by
  by_cases h : l=Z
  · rw [h,stepNilL]
  unfold at1 comparisonStep initM doneM
  simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,chooseE,condZ,condNZ h,pairE,incE,Equations.zero,lit]

theorem stepHeadsM (a b l r : M) :
    at1 comparisonStep (initM (consN a l) (consN b r)) =
      if a <ₚ b then doneM 1 else if a=b then initM l r else doneM 2 := by
  classical
  unfold at1 comparisonStep initM doneM
  simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,chooseE,condZ,
    condNZ (show consN a l≠Z from Equations.nz _),condNZ (show consN b r≠Z from Equations.nz _)]
  -- Split the literal arithmetic branch without evaluating the recursive program.
  by_cases h : a <ₚ b
  · rw [ltIfYes]
    · simp [pairE,incE,Equations.zero,lit,h]
    · simpa only [headE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,headCons] using h
  · have hle : b≤ₚ a := by rcases leOrLt b a with h'|h';exact h';exact False.elim (h h')
    rw [ltIfNo]
    · by_cases he : a=b
      · rw [eqIfSame]
        · simp only [pairE,Equations.zero,tailE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,tailCons,he,notLT,ite_false,ite_true]
        · simpa only [headE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,headCons] using he
      · rw [eqIfDiff]
        · simp [pairE,incE,Equations.zero,lit,h,he]
        · simpa only [headE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,headCons] using he
    · simpa only [headE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,headCons] using hle

def cmpMeasurePR : PR 1 :=
  chooseZero (one first (.proj 0)) (inc (one first (one second (.proj 0)))) .zero

theorem cmpMeasureEq (st fields : M) :
    at1 cmpMeasurePR (pairN st fields) = cond st (S (F fields)) Z := by
  unfold at1 cmpMeasurePR
  simp only [chooseE,incE,oneE,fE,gE,push,Equations.proj,Equations.zero,Fin.cases_zero,fstPair,sndPair]

theorem cmpProgress (s : M) : at1 comparisonStep s=s ∨ at1 cmpMeasurePR (at1 comparisonStep s)<ₚ at1 cmpMeasurePR s := by
  have he : s=pairN (F s) (pairN (F (G s)) (G (G s))) := by rw [decodePair,decodePair]
  let st := F s
  let l := F (G s)
  let r := G (G s)
  have e : s=pairN st (pairN l r) := he
  rw [e]
  by_cases hs : st=Z
  · right
    rw [hs]
    change at1 cmpMeasurePR (at1 comparisonStep (initM l r)) <ₚ at1 cmpMeasurePR (initM l r)
    have hm : at1 cmpMeasurePR (initM l r)=S l := by rw [initM,cmpMeasureEq,condZ,fstPair]
    rw [hm]
    rcases splitWord l with hl|⟨a,l',hl⟩
    · rw [hl,stepNilL,doneM,cmpMeasureEq]
      change cond (S (S Z)) (S (F Z)) Z <ₚ S Z
      rw [condS]; exact leR _
    · rcases splitWord r with hr|⟨b,r',hr⟩
      · rw [hr,stepNilR,doneM,cmpMeasureEq]
        change cond (S (S Z)) (S (F Z)) Z <ₚ S l
        rw [condS];exact leSucc (leZ _)
      · rw [hl,hr,stepHeadsM]
        split
        · rw [doneM,cmpMeasureEq]
          change cond (S Z) (S (F Z)) Z <ₚ S (consN a l')
          rw [condS];exact leSucc (leZ _)
        · split
          · rw [initM,cmpMeasureEq,condZ,fstPair]
            exact leSucc (consGrows a l')
          · rw [doneM,cmpMeasureEq]
            change cond (S (S Z)) (S (F Z)) Z <ₚ S (consN a l')
            rw [condS];exact leSucc (leZ _)
  · left
    exact stepFrozenM st _ hs

def cmpFuel (l r : M) : M := S (l ⊕ₚ r)
def cmpEnd (l r : M) := Aperture.PRA.Packed.run comparisonStep (cmpFuel l r) (initM l r)
def belowM (l r : M) := at2 belowPR l r

theorem belowEval (l r : M) : belowM l r =
    if F (cmpEnd l r) = (lit 1 : M) then O else Z := by
  unfold belowM at2 belowPR
  by_cases h : F (cmpEnd l r) = (lit 1 : M)
  · rw [eqIfSame]
    · simp only [incE,Equations.zero,lit,O,h,ite_true]
    · simp only [oneE,fE,twoE,iterE,incE,addE,pairE,Equations.zero,Equations.proj,push,Fin.cases_zero]
      exact h
  · rw [eqIfDiff]
    · simp only [Equations.zero,h,ite_false]
    · simp only [oneE,fE,twoE,iterE,incE,addE,pairE,Equations.zero,Equations.proj,push,Fin.cases_zero]
      exact h

theorem runFirstM (u : PR 1) (n s : M) :
    Aperture.PRA.Packed.run u (S n) s = Aperture.PRA.Packed.run u n (at1 u s) := by
  have he : S n=(S Z : M) ⊕ₚ n := by rw [addSucc,addZero]
  rw [he,Aperture.PRA.Packed.runPlus,runS,runZ]

theorem cmpEndPad (l r : M) :
    cmpEnd l r = Aperture.PRA.Packed.run comparisonStep (S l) (initM l r) := by
  have hm : at1 cmpMeasurePR (initM l r)=S l := by rw [initM,cmpMeasureEq,condZ,fstPair]
  unfold cmpEnd
  rw [measurePad comparisonStep cmpMeasurePR cmpProgress (initM l r) (cmpFuel l r)
    (by rw [hm]; exact leSucc (leParts _ _)),hm]

theorem cmpEndEq (a l r : M) : cmpEnd (consN a l) (consN a r)=cmpEnd l r := by
  unfold cmpEnd cmpFuel
  rw [runFirstM,stepHeadsM]
  simp only [notLT,ite_false,ite_true]
  have hm : at1 cmpMeasurePR (initM l r)=S l := by rw [initM,cmpMeasureEq,condZ,fstPair]
  rw [measurePad comparisonStep cmpMeasurePR cmpProgress (initM l r) (consN a l ⊕ₚ consN a r)
    (by rw [hm]; exact leTrans (consGrows _ _) (leParts _ _)),hm,
    measurePad comparisonStep cmpMeasurePR cmpProgress (initM l r) (S (l ⊕ₚ r))
    (by rw [hm]; exact leSucc (leParts _ _)),hm]

theorem cmpEndDone {l r : M} {i : Nat} (h : at1 comparisonStep (initM l r)=doneM i) (hi : i≠0) :
    cmpEnd l r=doneM i := by
  unfold cmpEnd cmpFuel
  rw [runFirstM,h]
  apply runStable
  apply stepFrozenM
  cases i with
  | zero => contradiction
  | succ i => exact Equations.nz _

theorem belowNilL (r : M) : belowM Z r=Z := by
  rw [belowEval,cmpEndDone (stepNilL r) (by decide),doneM,fstPair]
  have h : (lit 2 : M) ≠ lit 1 := fun he => Equations.nz _ (Equations.inj _ _ he)
  simp [h]
theorem belowNilR (l : M) : belowM l Z=Z := by
  rw [belowEval,cmpEndDone (stepNilR l) (by decide),doneM,fstPair]
  have h : (lit 2 : M) ≠ lit 1 := fun he => Equations.nz _ (Equations.inj _ _ he)
  simp [h]
theorem belowConsEq (a l r : M) : belowM (consN a l) (consN a r)=belowM l r := by
  rw [belowEval,cmpEndEq,belowEval]
theorem belowConsLt (a b l r : M) (h : a<ₚ b) :
    belowM (consN a l) (consN b r)=O := by
  have hstep : at1 comparisonStep (initM (consN a l) (consN b r))=doneM 1 := by rw [stepHeadsM];simp [h]
  rw [belowEval,cmpEndDone hstep (by decide),doneM,fstPair]
  simp
theorem belowConsGt (a b l r : M) (h : b<ₚ a) :
    belowM (consN a l) (consN b r)=Z := by
  have hne : a≠b := fun e => ltNe h e.symm
  have hnl : ¬a<ₚ b := fun he => notLT _ (leTrans he (leTrans (leStep _) h))
  have hstep : at1 comparisonStep (initM (consN a l) (consN b r))=doneM 2 := by rw [stepHeadsM];simp [hnl,hne]
  rw [belowEval,cmpEndDone hstep (by decide),doneM,fstPair]
  have h' : (lit 2 : M) ≠ lit 1 := fun he => Equations.nz _ (Equations.inj _ _ he)
  simp [h']

open Aperture.PRA.Object

-- Actual object-PRA laws for the same numerical comparator.
def consTerm (a b : Tm) : Tm := .succ (Tm.two (Aperture.Code.pair (.proj 0) (.proj 1)) a b)
def belowTerm (a b : Tm) := Tm.two belowPR a b
def eqLaw : Fm :=
  .eq (belowTerm (consTerm (.var 0) (.var 1)) (consTerm (.var 0) (.var 2)))
      (belowTerm (.var 1) (.var 2))
def ltLaw : Fm :=
  .imp (.eq (Tm.two (Aperture.Code.sub (.proj 0) (.proj 1)) (.succ (.var 0)) (.var 1)) .zero)
    (.eq (belowTerm (consTerm (.var 0) (.var 2)) (consTerm (.var 1) (.var 3))) (.succ .zero))
def gtLaw : Fm :=
  .imp (.eq (Tm.two (Aperture.Code.sub (.proj 0) (.proj 1)) (.succ (.var 1)) (.var 0)) .zero)
    (.eq (belowTerm (consTerm (.var 0) (.var 2)) (consTerm (.var 1) (.var 3))) .zero)

theorem consTermVal (ν : Nat → M) (a b : Tm) :
    (consTerm a b).val ν = consN (a.val ν) (b.val ν) := by
  unfold consTerm
  rw [Tm.valSucc,Tm.valTwo]
  unfold at2
  simp only [pairE,Equations.proj,push,Fin.cases_zero]
  rfl
omit [Model M] in
theorem belowTermVal (ν : Nat → M) (a b : Tm) :
    (belowTerm a b).val ν = belowM (a.val ν) (b.val ν) := by rw [belowTerm,Tm.valTwo];rfl

theorem eqLawDerives : Derives plain [] eqLaw := by
  apply complete
  intro M _ _ _ ν _
  simp only [eqLaw,Fm.holds,belowTermVal,consTermVal,Tm.val]
  exact belowConsEq _ _ _

theorem ltLawDerives : Derives plain [] ltLaw := by
  apply complete
  intro M _ _ _ ν _
  simp only [ltLaw,Fm.holds,belowTermVal,consTermVal,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro h
  apply belowConsLt
  unfold at2 at h
  simp only [subE,Equations.proj,push,Fin.cases_zero] at h
  exact h

theorem gtLawDerives : Derives plain [] gtLaw := by
  apply complete
  intro M _ _ _ ν _
  simp only [gtLaw,Fm.holds,belowTermVal,consTermVal,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro h
  apply belowConsGt
  unfold at2 at h
  simp only [subE,Equations.proj,push,Fin.cases_zero] at h
  exact h

#print axioms eqLawDerives
#print axioms ltLawDerives
#print axioms gtLawDerives
#print axioms belowConsEq
#print axioms belowConsLt
#print axioms belowConsGt
#print axioms cmpProgress
#print axioms stepHeadsM
end FiniteTrace.LazyPRCompare

