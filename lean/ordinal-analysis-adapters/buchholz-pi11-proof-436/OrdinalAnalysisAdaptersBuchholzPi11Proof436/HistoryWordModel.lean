import OrdinalAnalysisAdaptersBuchholzPi11Proof436.PathMorePRA
import ParameterFreeReadersCoding.HistoryPR
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Aperture.PRA.ParameterFreeHistoryModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open ParameterFreeReaders.Numeric (wordComparePR scanStepPR)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

def state (a b k : M) := pairN a (pairN b k)
def result (s : M) := G (G s)

theorem ltIfE {n : Nat} (a b u v : PR n) (xs : Fin n→M) :
    eval (ltIf a b u v) xs=if eval a xs<ₚ eval b xs then eval u xs else eval v xs := by
  rcases leOrLt (eval b xs) (eval a xs) with h|h
  · have hn : ¬eval a xs<ₚ eval b xs := fun he=>notLT _ (leTrans he h)
    rw [ltIfNo _ _ _ _ _ h,ite_eq_right hn]
  · rw [ltIfYes _ _ _ _ _ h,ite_eq_left h]

theorem stepM (a b k : M) :
    at1 scanStepPR (state a b k)=
      if k≠Z then state a b k else if a=Z then state a b (S (S Z))
      else if b=Z then state a b (S Z) else if head a<ₚ head b then state a b (S Z)
      else if head b<ₚ head a then state a b (S (S Z))
      else state (tail a) (tail b) Z := by
  unfold at1 scanStepPR state
  simp only [chooseE,oneE,fE,gE,push,Equations.proj,Fin.cases_zero,fstPair,sndPair,
    pairE,incE,Equations.zero,headE,tailE,ltIfE]
  by_cases hk:k=Z
  · rw [hk,condZ]; by_cases ha:a=Z
    · simp [ha,condZ]
    · rw [condNZ ha]; by_cases hb:b=Z
      · simp [hb,ha,condZ]
      · simp [ha,hb,condNZ hb]
  · simp [hk,condNZ hk]

def measurePR : PR 1 := chooseZero (one second (one second (.proj 0))) (inc (one first (.proj 0))) .zero

theorem measureM (a b k : M) : at1 measurePR (state a b k)=cond k (S a) Z := by
  unfold at1 measurePR state
  simp only [chooseE,incE,oneE,fE,gE,push,Equations.proj,Fin.cases_zero,fstPair,sndPair,Equations.zero]

theorem stepProgress (s : M) : at1 scanStepPR s=s ∨ at1 measurePR (at1 scanStepPR s)<ₚ at1 measurePR s := by
  have he : s=state (F s) (F (G s)) (result s) := by unfold state result;rw [decodePair,decodePair]
  let a := F s
  let b := F (G s)
  let k := result s
  change s=state a b k at he
  rw [he,stepM]
  by_cases hk:k=Z
  · right
    rw [hk,measureM,condZ]
    simp only [ne_eq,not_true_eq_false,ite_false,ite_true]
    by_cases ha:a=Z
    · rw [ite_eq_left ha,measureM,condS]; exact leSucc (leZ _)
    · rw [ite_eq_right ha]
      by_cases hb:b=Z
      · rw [ite_eq_left hb,measureM,condS]; exact leSucc (leZ _)
      · rw [ite_eq_right hb]
        split
        · rw [measureM,condS];exact leSucc (leZ _)
        · split
          · rw [measureM,condS];exact leSucc (leZ _)
          · rw [measureM,condZ];exact leSucc (shortTail ha)
  · left; rw [ite_eq_left hk]

def endM (a b : M) := Aperture.PRA.Packed.run scanStepPR (S a) (state a b Z)
def kbM (a b : M) := at2 wordComparePR a b

theorem endEq (a b : M) : kbM a b=if result (endM a b)=(S Z) then (S Z) else Z := by
  unfold kbM wordComparePR at2 endM result state
  simp only [eqIfE',oneE,gE,push,Equations.proj,Fin.cases_zero,
    twoE,iterE,incE,pairE,Equations.zero]
  rfl

theorem runFirst (u : PR 1) (n s : M) : Aperture.PRA.Packed.run u (S n) s=Aperture.PRA.Packed.run u n (at1 u s) := by
  have he : S n=(S Z : M)⊕ₚ n := by rw [addSucc,addZero]
  rw [he,Aperture.PRA.Packed.runPlus,runS,runZ]

theorem stepFrozen (a b k : M) (hk:k≠Z) : at1 scanStepPR (state a b k)=state a b k := by rw [stepM,ite_eq_left hk]

theorem endDone (a b k : M) (h:at1 scanStepPR (state a b Z)=state a b k) (hk:k≠Z) : endM a b=state a b k := by
  rw [endM,runFirst,h,runStable (stepFrozen a b k hk)]

theorem endConsEq (i l r : M) : endM (consN i l) (consN i r)=endM l r := by
  unfold endM
  rw [runFirst,stepM]
  simp only [ne_eq,not_true_eq_false,ite_false,ite_true,
    (show consN i l≠Z from Equations.nz _),(show consN i r≠Z from Equations.nz _),headCons,
    notLT,tailCons]
  have hm : at1 measurePR (state l r Z)=S l := by rw [measureM,condZ]
  rw [measurePad scanStepPR measurePR stepProgress (state l r Z) (consN i l)
    (by rw [hm]; exact consGrows i l),hm]

theorem kbNilL (r : M) : kbM Z r=Z := by
  have h : at1 scanStepPR (state Z r Z)=state Z r (S (S Z)) := by rw [stepM];simp
  rw [endEq,endDone Z r _ h (Equations.nz _),result,state,sndPair,sndPair]
  have he : (S (S Z):M)≠(S Z) := fun e=>Equations.nz Z (Equations.inj _ _ e)
  simp [he]

theorem kbNilR (l : M) (hl:l≠Z) : kbM l Z=(S Z) := by
  have h : at1 scanStepPR (state l Z Z)=state l Z (S Z) := by rw [stepM];simp [hl]
  rw [endEq,endDone l Z _ h (Equations.nz _),result,state,sndPair,sndPair,ite_eq_left rfl]

theorem kbConsEq (i l r : M) : kbM (consN i l) (consN i r)=kbM l r := by rw [endEq,endConsEq,endEq]

theorem kbConsLt (i j l r : M) (h:i<ₚ j) : kbM (consN i l) (consN j r)=(S Z) := by
  have e : at1 scanStepPR (state (consN i l) (consN j r) Z)=state (consN i l) (consN j r) (S Z) := by
    rw [stepM]; simp [headCons,h,(show consN i l≠Z from Equations.nz _),(show consN j r≠Z from Equations.nz _)]
  rw [endEq,endDone _ _ _ e (Equations.nz _),result,state,sndPair,sndPair,ite_eq_left rfl]

theorem kbConsGt (i j l r : M) (h:j<ₚ i) : kbM (consN i l) (consN j r)=Z := by
  have hn : ¬i<ₚ j := fun he=>notLT _ (leTrans he (leTrans (leStep _) h))
  have e : at1 scanStepPR (state (consN i l) (consN j r) Z)=state (consN i l) (consN j r) (S (S Z)) := by
    rw [stepM];simp [headCons,h,hn,(show consN i l≠Z from Equations.nz _),(show consN j r≠Z from Equations.nz _)]
  rw [endEq,endDone _ _ _ e (Equations.nz _),result,state,sndPair,sndPair]
  have he : (S (S Z):M)≠(S Z) := fun e=>Equations.nz Z (Equations.inj _ _ e)
  simp [he]

theorem kbZeroOne (a b : M) : kbM a b=Z ∨ kbM a b=(S Z) := by rw [endEq];split <;> simp

#print axioms stepM
#print axioms stepProgress
#print axioms kbNilL
#print axioms kbNilR
#print axioms kbConsEq
#print axioms kbConsLt
#print axioms kbConsGt
end Aperture.PRA.ParameterFreeHistoryModel
