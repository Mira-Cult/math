import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardTargetElimination
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree

theorem totalReaderRet (op : ParameterFreeReaders.Op) (v : Value) :
    totalReader op (.ret v .done)=.leaf (some v) := by
  have h : Acc (Step op) (.ret v .done) := ⟨_,fun _ hx=>by cases hx⟩
  rw [totalReaderAcc h,readerTreeDone]

theorem totalReaderLoopZero (op : ParameterFreeReaders.Op) (i : Nat) (z f : Value) :
    totalReader op (.loop i 0 z f .done)=.leaf (some z) := by
  rw [totalReaderNext (d:=.ret z .done) rfl (fun h=>⟨_,fun _ hx=>by cases hx;exact h⟩)]
  exact totalReaderRet op z

theorem continuationLoopNext (op : ParameterFreeReaders.Op) (i n : Nat) (f z : Value) :
    readerContinuation op (.recNext i n f .done) z = totalReader op (.loop (i+1) n z f .done) := by
  change totalReader op (.ret z (.recNext i n f .done))=_
  apply totalReaderNext rfl
  intro h
  constructor
  intro y hy
  cases hy
  exact h

theorem continuationLoopAt (op : ParameterFreeReaders.Op) (i n : Nat) (z f g : Value)
    (h : Acc (Step op) (.ret g (.recAt i n z f .done))) :
    readerContinuation op (.recAt i n z f .done) g =
      (totalReader op (.call g z .done)).graft
        (fun w=>totalReader op (.loop (i+1) n w f .done)) := by
  classical
  unfold readerContinuation
  rw [dite_eq_left h,readerTreeNext _ (d:=.call g z (.recNext i n f .done)) rfl]
  let ha := h.inv .loopAt
  have hg := appendAccPull op (.call g z .done) (.recNext i n f .done) ha
  rw [totalReaderAcc hg]
  have hg' := readerGraft hg (.recNext i n f .done) ha
  change readerTree op (.call g z (.recNext i n f .done)) ha=_ at hg'
  rw [hg']
  exact congrArg _ (funext (continuationLoopNext op i n f))

theorem readerLoopSucc (op : ParameterFreeReaders.Op) (i n : Nat) (z f : Value)
    (h : Acc (Step op) (.loop i (n+1) z f .done)) :
    readerTree op (.loop i (n+1) z f .done) h =
      (totalReader op (.call f (.num i) .done)).graft (fun g=>
        (totalReader op (.call g z .done)).graft (fun w=>
           totalReader op (.loop (i+1) n w f .done))) := by
  rw [readerTreeNext _ (d:=.call f (.num i) (.recAt i n z f .done)) rfl]
  let ha := h.inv .loopSucc
  have hf := appendAccPull op (.call f (.num i) .done) (.recAt i n z f .done) ha
  rw [totalReaderAcc hf]
  have hf' := readerGraft hf (.recAt i n z f .done) ha
  change readerTree op (.call f (.num i) (.recAt i n z f .done)) ha=_ at hf'
  rw [hf']
  apply graftCongr
  intro g hg
  exact continuationLoopAt op i n z f g (returnContinuationAcc hf _ ha g hg)

theorem continuationRecStep (op : ParameterFreeReaders.Op) (n : Nat) (z f : Value) :
    readerContinuation op (.recS n z .done) f = totalReader op (.loop 0 n z f .done) := by
  change totalReader op (.ret f (.recS n z .done))=_
  apply totalReaderNext rfl
  intro h
  constructor
  intro y hy
  cases hy
  exact h

theorem continuationRecBase (op : ParameterFreeReaders.Op) (n : Nat) (z : Value) (s : Term) (e : List Value)
    (h : Acc (Step op) (.ret z (.recZ n s e .done))) :
    readerContinuation op (.recZ n s e .done) z =
      (totalReader op (.eval s e .done)).graft (fun f=>totalReader op (.loop 0 n z f .done)) := by
  classical
  unfold readerContinuation
  rw [dite_eq_left h,readerTreeNext _ (d:=.eval s e (.recS n z .done)) rfl]
  let ha := h.inv .recBase
  have hs := appendAccPull op (.eval s e .done) (.recS n z .done) ha
  rw [totalReaderAcc hs]
  have hs' := readerGraft hs (.recS n z .done) ha
  change readerTree op (.eval s e (.recS n z .done)) ha=_ at hs'
  rw [hs']
  exact congrArg _ (funext (continuationRecStep op n z))

noncomputable def recurAfterCount (op : ParameterFreeReaders.Op) (z s : Term) (e : List Value) :
    Value→ReturnTree Value
 | .num n => (totalReader op (.eval z e .done)).graft (fun a=>
      (totalReader op (.eval s e .done)).graft (fun f=>totalReader op (.loop 0 n a f .done)))
 | _=>.leaf none

theorem continuationRecCount (op : ParameterFreeReaders.Op) (z s : Term) (e : List Value) (v : Value)
    (h : Acc (Step op) (.ret v (.recN z s e .done))) :
    readerContinuation op (.recN z s e .done) v = recurAfterCount op z s e v := by
  classical
  unfold readerContinuation
  rw [dite_eq_left h]
  cases v with
  | lam | poly => rw [readerTreeStuck _ rfl]; rfl
  | num n =>
    rw [readerTreeNext _ (d:=.eval z e (.recZ n s e .done)) rfl]
    let ha := h.inv .recCount
    have hz := appendAccPull op (.eval z e .done) (.recZ n s e .done) ha
    change _=(totalReader op (.eval z e .done)).graft _
    rw [totalReaderAcc hz]
    have hz' := readerGraft hz (.recZ n s e .done) ha
    change readerTree op (.eval z e (.recZ n s e .done)) ha=_ at hz'
    rw [hz']
    apply graftCongr
    intro a ha'
    exact continuationRecBase op n a s e (returnContinuationAcc hz _ ha a ha')

theorem readerRec (op : ParameterFreeReaders.Op) (n z s : Term) (e : List Value)
    (h : Acc (Step op) (.eval (.recur n z s) e .done)) :
    readerTree op (.eval (.recur n z s) e .done) h =
      (totalReader op (.eval n e .done)).graft (recurAfterCount op z s e) := by
  rw [readerTreeNext _ (d:=.eval n e (.recN z s e .done)) rfl]
  let ha := h.inv .recur
  have hn := appendAccPull op (.eval n e .done) (.recN z s e .done) ha
  rw [totalReaderAcc hn]
  have hn' := readerGraft hn (.recN z s e .done) ha
  change readerTree op (.eval n e (.recN z s e .done)) ha=_ at hn'
  rw [hn']
  apply graftCongr
  intro v hv
  exact continuationRecCount op z s e v (returnContinuationAcc hn _ ha v hv)

#print axioms readerRec
#print axioms readerLoopSucc
end Aperture.Graded.Port.DirectReader
