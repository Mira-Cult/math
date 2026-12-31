import OrdinalAnalysisAdaptersBuchholzPRA436.WordConversionsModel
import OrdinalAnalysisAdaptersBuchholzPRA436.LegalModel
import ParameterFreeReadersCoding.DomainOperations

/-! Exact word operations for the existing native term PR programs. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open PackedWords.PRAModel (reverseZero reverseCons appendValue reverseAppendLaw appendCons reverseInvolutive appendZeroLeft runFirst)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl
omit [Ops M] [Model M] in
private theorem push2 {n : Nat} (x y z : M) (v : Fin n→M) : push x (push y (push z v)) 2=z := rfl

theorem wordTermZero : at1 wordTermPR (Z:M)=Z :=
  lettersInjective _ _ (by rw [lettersWordTermModel,lettersZero])

theorem wordTermCons (p w : M) :
    at1 wordTermPR (consN p w)=node (Packed.F p) (Packed.G p) (at1 wordTermPR w) := by
  apply lettersInjective
  rw [lettersWordTermModel,lettersNode,lettersWordTermModel,decodePair]

theorem lettersAppend (t u : M) :
    at1 lettersPR (at2 termAppendPR t u)=at2 PackedWords.appendPR (at1 lettersPR t) (at1 lettersPR u) := by
  have h : at2 termAppendPR t u=at1 wordTermPR (at2 PackedWords.appendPR (at1 lettersPR t) (at1 lettersPR u)) := by
    unfold at2 termAppendPR
    simp only [oneE,twoE,Equations.proj,push0,push1]
    rfl
  rw [h,lettersWordTermModel]

theorem termAppendZeroLeft (u : M) : at2 termAppendPR Z u=u :=
  lettersInjective _ _ (by rw [lettersAppend,lettersZero,appendZeroLeft])

theorem termAppendZeroRight (t : M) : at2 termAppendPR t Z=t :=
  lettersInjective _ _ (by rw [lettersAppend,lettersZero,reverseInvolutive])

theorem termAppendNode (i a t u : M) :
    at2 termAppendPR (node i a t) u=node i a (at2 termAppendPR t u) := by
  apply lettersInjective
  rw [lettersAppend,lettersNode,lettersNode,lettersAppend,appendCons]

private def appendAssocCheck : PR 2 :=
  let x : PR 2 := .proj 0
  let y := one first (.proj 1)
  let z := one second (.proj 1)
  eqIf (two termAppendPR (two termAppendPR x y) z)
    (two termAppendPR x (two termAppendPR y z)) (inc .zero) .zero

private theorem appendAssocExact (x y z : M) :
    at2 appendAssocCheck x (pairN y z)=Aperture.PRA.O ↔
      at2 termAppendPR (at2 termAppendPR x y) z=at2 termAppendPR x (at2 termAppendPR y z) := by
  unfold at2 appendAssocCheck
  rw [eqIfE']
  simp only [twoE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  change (if at2 termAppendPR (at2 termAppendPR x y) z=at2 termAppendPR x (at2 termAppendPR y z)
    then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false (fun e=>Equations.nz _ e.symm) h

theorem termAppendAssoc (x y z : M) :
    at2 termAppendPR (at2 termAppendPR x y) z=at2 termAppendPR x (at2 termAppendPR y z) := by
  apply (appendAssocExact x y z).mp
  apply strongBool appendAssocCheck (pairN y z)
  intro w ih
  apply (appendAssocExact w y z).mpr
  rcases splitNode w with rfl|⟨i,a,t,rfl⟩
  · rw [termAppendZeroLeft,termAppendZeroLeft]
  · rw [termAppendNode,termAppendNode,termAppendNode,(appendAssocExact t y z).mp (ih t (nodeTailLT _ _ _))]

theorem repeatZero (a : M) : at2 PackedWords.repeatPR Z a=Z := by
  unfold at2 PackedWords.repeatPR
  rw [Equations.recZ,Equations.zero]

theorem repeatSucc (n a : M) :
    at2 PackedWords.repeatPR (S n) a=consN a (at2 PackedWords.repeatPR n a) := by
  unfold at2 PackedWords.repeatPR
  rw [Equations.recS,incE,pairE,Equations.proj,Equations.proj]
  rfl

theorem termRepeatValue (n a : M) :
    at2 termRepeatPR n a=at1 wordTermPR (at2 PackedWords.repeatPR n a) := by
  unfold at2 termRepeatPR
  rw [oneE,twoE,Equations.proj,Equations.proj]
  rfl

theorem termRepeatZero (a : M) : at2 termRepeatPR Z a=Z := by
  rw [termRepeatValue,repeatZero,wordTermZero]

theorem termRepeatSucc (n a : M) :
    at2 termRepeatPR (S n) a=node (Packed.F a) (Packed.G a) (at2 termRepeatPR n a) := by
  rw [termRepeatValue,repeatSucc,wordTermCons,←termRepeatValue]

theorem appendOneValue (u p : M) :
    at2 appendOnePR u p=at2 termAppendPR u (at1 singletonPR p) := by
  unfold at2 appendOnePR
  rw [twoE,oneE,Equations.proj,Equations.proj]
  rfl

theorem prefixExtensionValue (u p v : M) :
    at3 prefixExtensionPR u p v=at2 termAppendPR u (at2 termAppendPR (at1 singletonPR p) v) := by
  unfold at3 prefixExtensionPR
  simp only [twoE,oneE,Equations.proj,push0,push1,push2]

theorem singletonAny (p : M) : at1 singletonPR p=node (Packed.F p) (Packed.G p) Z := by
  have h := singletonM (Packed.F p) (Packed.G p)
  rwa [decodePair] at h

theorem singletonAppend (p v : M) :
    at2 termAppendPR (at1 singletonPR p) v=node (Packed.F p) (Packed.G p) v := by
  rw [singletonAny,termAppendNode,termAppendZeroLeft]

theorem repeatAppendOne (p n : M) :
    at2 appendOnePR (at2 termRepeatPR n p) p=at2 termRepeatPR (S n) p := by
  refine Model.induction (fun n => at2 appendOnePR (at2 termRepeatPR n p) p=at2 termRepeatPR (S n) p)
    (by pra_matrix) ?_ ?_ n
  · rw [termRepeatZero,appendOneValue,termAppendZeroLeft,termRepeatSucc,termRepeatZero,singletonAny]
  · intro i ih
    rw [appendOneValue,termRepeatSucc,termAppendNode,←appendOneValue,ih,termRepeatSucc (S i) p,termRepeatSucc i p]

theorem repeatPrefixValue (u p n : M) :
    at3 repeatPrefixPR u p n=at2 termAppendPR u (at2 termRepeatPR n p) := by
  unfold at3 repeatPrefixPR
  simp only [twoE,Equations.proj,push0,push1,push2]

theorem repeatPrefixZeroM (u p : M) : at3 repeatPrefixPR u p Z=u := by
  rw [repeatPrefixValue,termRepeatZero,termAppendZeroRight]

theorem repeatPrefixStepM (u p n : M) :
    at2 appendOnePR (at3 repeatPrefixPR u p n) p=at3 repeatPrefixPR u p (S n) := by
  rw [repeatPrefixValue,appendOneValue,termAppendAssoc,←appendOneValue,repeatAppendOne,repeatPrefixValue]

#print axioms termAppendAssoc
#print axioms termRepeatSucc
#print axioms repeatPrefixStepM
end ParameterFreeReaders.Buchholz.PRAModel
