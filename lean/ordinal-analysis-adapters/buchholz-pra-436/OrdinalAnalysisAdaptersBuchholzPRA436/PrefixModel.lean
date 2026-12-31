import OrdinalAnalysisAdaptersBuchholzPRA436.WordAlgebraModel

/-! Length, prefix and suffix operations on the original numerical words. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open PackedWords.PRAModel (descendingTest appendCons appendZeroLeft)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl

theorem dropStepModel (w : M) : at1 PackedWords.dropStepPR w=tail w := by
  rcases splitWord w with rfl|⟨p,u,rfl⟩
  · unfold at1 PackedWords.dropStepPR
    simp only [chooseE,Equations.proj,push0,condZ,Equations.zero,tail,predZ,sndZ]
  · unfold at1 PackedWords.dropStepPR
    simp only [chooseE,Equations.proj,push0,consN,condS,tailE]

theorem dropModel (n w : M) : at2 PackedWords.dropPR n w=drop n w := by
  have h : ∀ j, Packed.run PackedWords.dropStepPR j w=drop j w := by
    refine Model.induction _ (by unfold drop Packed.run; pra_matrix) ?_ ?_
    · rw [runZ,dropZ]
    · intro j ih; rw [runS,dropStepModel,ih,dropS]
  unfold at2 PackedWords.dropPR
  rw [twoE,Equations.proj,Equations.proj]
  exact h n

theorem termDropModel (n t : M) :
    at1 lettersPR (at2 termDropPR n t)=drop n (at1 lettersPR t) := by
  have he : at2 termDropPR n t=at1 wordTermPR (at2 PackedWords.dropPR n (at1 lettersPR t)) := by
    unfold at2 termDropPR
    simp only [oneE,twoE,Equations.proj,push0,push1]
    rfl
  rw [he,lettersWordTermModel,dropModel]

def lengthToPR : PR 2 :=
  one second (two (iterate PackedWords.lengthStepPR) (.proj 0) (pair (.proj 0) (.proj 1)))

theorem lengthStepZero (n : M) :
    at1 PackedWords.lengthStepPR (pairN Z n)=pairN Z n := by
  unfold at1 PackedWords.lengthStepPR
  simp only [chooseE,oneE,fE,Equations.proj,push0,fstPair,condZ]

theorem lengthStepCons (p w n : M) :
    at1 PackedWords.lengthStepPR (pairN (consN p w) n)=pairN w (S n) := by
  unfold at1 PackedWords.lengthStepPR
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,consN,condS,pairE,incE,tailE]
  change pairN (tail (consN p w)) (S n)=_
  rw [tailCons]

private theorem lengthMeasure (s : M) :
    at1 PackedWords.lengthStepPR s=s ∨ at1 first (at1 PackedWords.lengthStepPR s)<ₚ at1 first s := by
  have e := (decodePair s).symm
  rcases splitWord (Packed.F s) with hz|⟨p,w,hw⟩
  · left
    conv => lhs; rw [e,hz,lengthStepZero]
    rw [← hz,decodePair]
  · right
    change Packed.F (at1 PackedWords.lengthStepPR s)<ₚ Packed.F s
    conv => lhs; rw [e,hw,lengthStepCons,fstPair]
    rw [hw]; exact leSucc (sndSmall p w)

theorem lengthToValue (w n : M) :
    at2 lengthToPR w n=Packed.G (Packed.run PackedWords.lengthStepPR w (pairN w n)) := by
  unfold at2 lengthToPR
  simp only [oneE,gE,twoE,pairE,Equations.proj,push0,push1,iterE]

theorem lengthToZero (n : M) : at2 lengthToPR Z n=n := by
  rw [lengthToValue,runZ,sndPair]

theorem lengthToCons (p w n : M) :
    at2 lengthToPR (consN p w) n=at2 lengthToPR w (S n) := by
  rw [lengthToValue,lengthToValue]
  have h := finishStep PackedWords.lengthStepPR first lengthMeasure (pairN (consN p w) n)
  rw [lengthStepCons] at h
  change Packed.run PackedWords.lengthStepPR (Packed.F (pairN (consN p w) n)) (pairN (consN p w) n)=
    Packed.run PackedWords.lengthStepPR (Packed.F (pairN w (S n))) (pairN w (S n)) at h
  rw [fstPair,fstPair] at h
  rw [h]

private def lengthCheck : PR 1 :=
  eqIf (two lengthToPR first second)
    (Aperture.Code.add second (one widthCode first)) (inc .zero) .zero

private theorem lengthCheckExact (w n : M) :
    at1 lengthCheck (pairN w n)=Aperture.PRA.O ↔ at2 lengthToPR w n=n ⊕ₚ Rows.width w := by
  unfold at1 lengthCheck
  rw [eqIfE']
  simp only [twoE,oneE,addE,incE,Equations.zero]
  change (if at2 lengthToPR (Packed.F (pairN w n)) (Packed.G (pairN w n))=
    Packed.G (pairN w n) ⊕ₚ Rows.width (Packed.F (pairN w n)) then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
  simp only [fstPair,sndPair]
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false (fun e=>Equations.nz _ e.symm) h

private theorem lengthCheckFixed (s : M) (h : at1 PackedWords.lengthStepPR s=s) :
    at1 lengthCheck s=Aperture.PRA.O := by
  let w := Packed.F s
  let n := Packed.G s
  have e : s=pairN w n := (decodePair _).symm
  rw [e] at h ⊢
  rcases splitWord w with hz|⟨p,u,hu⟩
  · rw [hz]; exact (lengthCheckExact _ _).mpr (by rw [lengthToZero,widthNil,addZ])
  · rw [hu,lengthStepCons] at h
    have he := congrArg Packed.F h
    rw [fstPair,fstPair] at he
    have hlt : u<ₚ consN p u := leSucc (sndSmall p u)
    rw [←he] at hlt
    exact False.elim (notLT _ hlt)

private theorem lengthCheckBack (s : M) (h : at1 lengthCheck (at1 PackedWords.lengthStepPR s)=Aperture.PRA.O) :
    at1 lengthCheck s=Aperture.PRA.O := by
  let w := Packed.F s
  let n := Packed.G s
  have e : s=pairN w n := (decodePair _).symm
  rw [e] at h ⊢
  rcases splitWord w with hz|⟨p,u,hu⟩
  · rw [hz,lengthStepZero] at h; rw [hz]; exact h
  · rw [hu,lengthStepCons] at h
    rw [hu]
    apply (lengthCheckExact _ _).mpr
    rw [lengthToCons,(lengthCheckExact _ _).mp h,widthCons,addSucc,addS]

theorem actualLength (w : M) : at1 PackedWords.lengthPR w=Rows.width w := by
  have e := (lengthCheckExact w (Z:M)).mp
    (descendingTest PackedWords.lengthStepPR first lengthCheck lengthMeasure lengthCheckFixed lengthCheckBack _)
  rw [addZero] at e
  have h : at1 PackedWords.lengthPR w=at2 lengthToPR w Z := by
    unfold at1 PackedWords.lengthPR lengthToPR at2
    simp only [oneE,gE,twoE,pairE,Equations.proj,push0,push1,Equations.zero,iterE]
  exact h.trans e

theorem termLengthModel (t : M) : at1 termLengthPR t=Rows.width (at1 lettersPR t) := by
  unfold at1 termLengthPR
  rw [oneE,oneE,Equations.proj]
  apply actualLength

private def dropAppendCheck : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  eqIf (two PackedWords.dropPR (one widthCode a) (two PackedWords.appendPR a b))
    b (inc .zero) .zero

private theorem dropAppendExact (a b : M) :
    at2 dropAppendCheck a b=Aperture.PRA.O ↔ drop (Rows.width a) (at2 PackedWords.appendPR a b)=b := by
  unfold at2 dropAppendCheck
  rw [eqIfE']
  simp only [twoE,oneE,Equations.proj,push0,push1,incE,Equations.zero,dropModel]
  change (if drop (Rows.width a) (at2 PackedWords.appendPR a b)=b then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false (fun e=>Equations.nz _ e.symm) h

theorem dropAppendModel (a b : M) : drop (Rows.width a) (at2 PackedWords.appendPR a b)=b := by
  apply (dropAppendExact a b).mp
  apply strongBool dropAppendCheck b
  intro x ih
  apply (dropAppendExact x b).mpr
  rcases splitWord x with rfl|⟨p,t,rfl⟩
  · rw [widthNil,appendZeroLeft,dropZ]
  · rw [widthCons,appendCons,dropCons]
    exact (dropAppendExact t b).mp (ih t (leSucc (sndSmall p t)))

theorem termDropAppendModel (t u : M) : at2 termDropPR (at1 termLengthPR t) (at2 termAppendPR t u)=u := by
  apply lettersInjective
  rw [termDropModel,termLengthModel,lettersAppend,dropAppendModel]

theorem termDropZero (t : M) : at2 termDropPR Z t=t :=
  lettersInjective _ _ (by rw [termDropModel,dropZ])

theorem termDropOneNode (j a t : M) : at2 termDropPR Aperture.PRA.O (node j a t)=t := by
  apply lettersInjective
  rw [termDropModel,lettersNode]
  change drop (S Z) (consN (pairN j a) (at1 lettersPR t))=_
  rw [dropCons,dropZ]

theorem principalHeadNode (j a t : M) :
    at1 principalHeadPR (node j a t)=pairN j a := by
  unfold at1 principalHeadPR
  rw [headE,oneE,Equations.proj]
  change head (at1 lettersPR (node j a t))=_
  rw [lettersNode,headCons]


theorem termLengthZero : at1 termLengthPR (Z:M)=Z := by
  rw [termLengthModel,lettersZero,widthNil]

theorem termLengthNode (i a t : M) :
    at1 termLengthPR (node i a t)=S (at1 termLengthPR t) := by
  rw [termLengthModel,lettersNode,widthCons,termLengthModel]

theorem termDropSuccNode (n j a t : M) :
    at2 termDropPR (S n) (node j a t)=at2 termDropPR n t := by
  apply lettersInjective
  rw [termDropModel,termDropModel,lettersNode,dropCons]

theorem suffixNode (i a u j b z : M) :
    at2 termDropPR (at1 termLengthPR (node i a u)) (node j b z)=
      at2 termDropPR (at1 termLengthPR u) z := by
  rw [termLengthNode,termDropSuccNode]

#print axioms suffixNode
#print axioms actualLength
#print axioms termDropAppendModel
#print axioms principalHeadNode
end ParameterFreeReaders.Buchholz.PRAModel
