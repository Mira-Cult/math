import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderApplication
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree

theorem totalReaderNext {op c d} (he : head op c=.next d)
    (inv : Acc (Step op) d→Acc (Step op) c) :
    totalReader op c=totalReader op d := by
  classical
  by_cases hc : Acc (Step op) c
  · rw [totalReaderAcc hc,totalReaderAcc (hc.inv (headNext op c d he))]
    exact readerTreeNext _ he
  · have hd : ¬Acc (Step op) d := fun h=>hc (inv h)
    unfold totalReader
    rw [dite_eq_right hc,dite_eq_right hd]

theorem totalReaderBeta (op : ParameterFreeReaders.Op) (t : Term) (e : List Value) (v : Value) :
    totalReader op (.call (.lam t e) v .done) = totalReader op (.eval t (v::e) .done) := by
  apply totalReaderNext rfl
  intro hc
  constructor
  intro y hy
  cases hy
  exact hc

theorem totalReaderNum (op : ParameterFreeReaders.Op) (n : Nat) (e : List Value) :
    totalReader op (.eval (.num n) e .done)=.leaf (some (.num n)) := by
  have h : Acc (Step op) (.ret (.num n) .done) := ⟨_,fun _ h=>by cases h⟩
  rw [totalReaderNext (d:=.ret (.num n) .done) rfl (fun ha=>⟨_,fun _ h=>by cases h;exact ha⟩)]
  rw [totalReaderAcc h,readerTreeDone]

theorem continuationOpen (op : ParameterFreeReaders.Op) (t : Term) (e : List Value) :
    readerContinuation op (.opening .done) (.poly t e)=totalReader op (.eval t e .done) := by
  classical
  unfold readerContinuation
  change totalReader op (.ret (.poly t e) (.opening .done))=_
  apply totalReaderNext rfl
  intro h
  constructor
  intro y hy
  cases hy
  exact h

noncomputable def openValue (op : ParameterFreeReaders.Op) : Value→ReturnTree Value
 | .poly t e=>totalReader op (.eval t e .done)
 | _=>.leaf none

theorem continuationOpenAll (op : ParameterFreeReaders.Op) (v : Value) :
    readerContinuation op (.opening .done) v = openValue op v := by
  cases v with
  | num n =>
    have h : Acc (Step op) (.ret (.num n) (.opening .done)) := ⟨_,fun _ hx=>by cases hx⟩
    unfold readerContinuation openValue
    rw [dite_eq_left h,readerTreeStuck _ rfl]
  | lam t e =>
    have h : Acc (Step op) (.ret (.lam t e) (.opening .done)) := ⟨_,fun _ hx=>by cases hx⟩
    unfold readerContinuation openValue
    rw [dite_eq_left h,readerTreeStuck _ rfl]
  | poly t e => exact continuationOpen op t e

theorem readerSpec (op : ParameterFreeReaders.Op) (t : Term) (e : List Value)
    (h : Acc (Step op) (.eval (.spec t) e .done)) :
    readerTree op (.eval (.spec t) e .done) h =
      (totalReader op (.eval t e .done)).graft (openValue op) := by
  rw [readerTreeNext _ (d:=.eval t e (.opening .done)) rfl]
  let ha := h.inv .spec
  have ht := appendAccPull op (.eval t e .done) (.opening .done) ha
  rw [totalReaderAcc ht]
  have hg := readerGraft ht (.opening .done) ha
  change readerTree op (.eval t e (.opening .done)) ha=_ at hg
  rw [hg]
  exact congrArg _ (funext (continuationOpenAll op))

theorem totalReaderVar (op : ParameterFreeReaders.Op) (e : List Value) (i : Nat) (v : Value)
    (he : e[i]?=some v) : totalReader op (.eval (.var i) e .done)=.leaf (some v) := by
  have h : Acc (Step op) (.ret v .done) := ⟨_,fun _ hx=>by cases hx⟩
  have he' : head op (.eval (.var i) e .done)=.next (.ret v .done) := by
    simp [head,privateNext,he]
  rw [totalReaderNext he' (fun ha=>⟨_,fun _ hx=>by cases hx; rename_i eq; rw [he] at eq; cases eq; exact ha⟩)]
  rw [totalReaderAcc h,readerTreeDone]

#print axioms readerSpec
#print axioms totalReaderBeta
#print axioms totalReaderVar
end Aperture.Graded.Port.DirectReader
