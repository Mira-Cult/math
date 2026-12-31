import OrdinalAnalysisAdaptersBuchholzPRA436.PrefixModel

/-! Actual principal membership scanner, with numerical model recursion
and no external standard-word assumption. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl
omit [Ops M] [Model M] in
private theorem push3 {n : Nat} (x y z w : M) (v : Fin n→M) : push x (push y (push z (push w v))) 3=w := rfl

theorem containsStepMarked (p f w : M) (h : f≠Z) :
    at2 PackedWords.containsStepPR p (pairN f w)=pairN f w := by
  unfold at2 PackedWords.containsStepPR
  rw [chooseE]
  simp only [oneE,fE,Equations.proj,push1,fstPair]
  rw [condNZ h]

theorem containsStepZero (p : M) :
    at2 PackedWords.containsStepPR p (pairN Z Z)=pairN Z Z := by
  unfold at2 PackedWords.containsStepPR
  simp only [chooseE,oneE,fE,gE,Equations.proj,push1,fstPair,sndPair,condZ]

theorem containsStepCons (p a w : M) :
    at2 PackedWords.containsStepPR p (pairN Z (consN a w))=
      pairN (if a=p then Aperture.PRA.O else Z) w := by
  unfold at2 PackedWords.containsStepPR
  simp only [chooseE,oneE,fE,gE,Equations.proj,push1,fstPair,sndPair,condZ,consN,condS]
  rw [eqIfE']
  simp only [headE,tailE,oneE,gE,Equations.proj,push0,push1,sndPair,pairE,incE,Equations.zero]
  change (if head (consN a w)=p then pairN Aperture.PRA.O (tail (consN a w))
    else pairN Z (tail (consN a w)))=_
  rw [headCons,tailCons]
  split <;> rfl

def containsLift : PR 1 := pair first (two PackedWords.containsStepPR first second)
def containsMeasurePR : PR 1 := one second second

theorem containsLiftValue (p s : M) :
    at1 containsLift (pairN p s)=pairN p (at2 PackedWords.containsStepPR p s) := by
  unfold at1 containsLift
  simp only [pairE,twoE]
  change pairN (Packed.F (pairN p s)) (at2 PackedWords.containsStepPR (Packed.F (pairN p s)) (Packed.G (pairN p s)))=_
  rw [fstPair,sndPair]

theorem containsMeasureValue (p f w : M) :
    at1 containsMeasurePR (pairN p (pairN f w))=w := by
  unfold at1 containsMeasurePR
  rw [oneE,gE]
  change Packed.G (Packed.G (pairN p (pairN f w)))=_
  rw [sndPair,sndPair]

private theorem containsDecrease (s : M) :
    at1 containsLift s=s ∨ at1 containsMeasurePR (at1 containsLift s)<ₚ at1 containsMeasurePR s := by
  let p := Packed.F s
  let f := Packed.F (Packed.G s)
  let w := Packed.G (Packed.G s)
  have e : s=pairN p (pairN f w) := by unfold p f w; rw [decodePair,decodePair]
  rw [e,containsLiftValue]
  by_cases h : f=Z
  · rw [h]
    rcases splitWord w with hz|⟨a,u,hu⟩
    · rw [hz,containsStepZero]; exact .inl rfl
    · rw [hu,containsStepCons,containsMeasureValue,containsMeasureValue]
      exact .inr (leSucc (sndSmall a u))
  · exact .inl (congrArg (pairN p) (containsStepMarked _ _ _ h))

def containsLoopPR : PR 3 := .recN (.proj 0) (two PackedWords.containsStepPR (.proj 3) (.proj 0))

theorem containsLoopZero (s p : M) : at3 containsLoopPR Z s p=s := by
  unfold at3 containsLoopPR
  rw [Equations.recZ,Equations.proj]
  rfl

theorem containsLoopSucc (n s p : M) :
    at3 containsLoopPR (S n) s p=at2 PackedWords.containsStepPR p (at3 containsLoopPR n s p) := by
  unfold at3 containsLoopPR
  rw [Equations.recS,twoE,Equations.proj,Equations.proj]
  simp only [push3,push0]

theorem containsRun (p n s : M) :
    Packed.run containsLift n (pairN p s)=pairN p (at3 containsLoopPR n s p) := by
  refine Model.induction (fun n => Packed.run containsLift n (pairN p s)=pairN p (at3 containsLoopPR n s p)) (by unfold Packed.run; pra_matrix) ?_ ?_ n
  · rw [runZ,containsLoopZero]
  · intro n ih; rw [runS,ih,containsLiftValue,containsLoopSucc]

theorem containsValue (p w : M) :
    at2 PackedWords.containsPR p w=Packed.F (Packed.G (Packed.run containsLift w (pairN p (pairN Z w)))) := by
  unfold at2 PackedWords.containsPR
  simp only [oneE,fE,threeE,pairE,Equations.proj,push0,push1,Equations.zero]
  rw [containsRun,sndPair]
  rfl

theorem containsZero (p : M) : at2 PackedWords.containsPR p Z=Z := by
  rw [containsValue,runZ,sndPair,fstPair]

theorem containsCons (p a w : M) :
    at2 PackedWords.containsPR p (consN a w)=
      if a=p then Aperture.PRA.O else at2 PackedWords.containsPR p w := by
  rw [containsValue]
  have h := finishStep containsLift containsMeasurePR containsDecrease (pairN p (pairN Z (consN a w)))
  rw [containsLiftValue,containsStepCons,containsMeasureValue,containsMeasureValue] at h
  rw [h]
  by_cases he : a=p
  · rw [ite_eq_left he,ite_eq_left he]
    have ho : (Aperture.PRA.O : M)≠Z := Equations.nz _
    have e : at1 containsLift (pairN p (pairN Aperture.PRA.O w))=pairN p (pairN Aperture.PRA.O w) := by
      rw [containsLiftValue,containsStepMarked _ _ _ ho]
    rw [runStable e,sndPair,fstPair]
  · rw [ite_eq_right he,ite_eq_right he,←containsValue]

theorem principalMemberValue (p t : M) :
    at2 principalMemberPR p t=at2 PackedWords.containsPR p (at1 lettersPR t) := by
  unfold at2 principalMemberPR
  rw [twoE,oneE,Equations.proj,Equations.proj]
  rfl

theorem principalMemberZero (p : M) : at2 principalMemberPR p Z=Z := by
  rw [principalMemberValue,lettersZero,containsZero]

theorem principalMemberNode (p j a t : M) :
    at2 principalMemberPR p (node j a t)=
      if pairN j a=p then Aperture.PRA.O else at2 principalMemberPR p t := by
  rw [principalMemberValue,lettersNode,containsCons,←principalMemberValue]

#print axioms containsCons
#print axioms principalMemberNode
end ParameterFreeReaders.Buchholz.PRAModel
