import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardTargetFrames
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderCombinators
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree

theorem appendAccPull (op : ParameterFreeReaders.Op) (c : Config) (k : Stack)
    (h : Acc (Step op) (appendConfig c k)) : Acc (Step op) c := by
  generalize e : appendConfig c k=z at h
  induction h generalizing c with
  | intro z hz ih =>
    constructor
    intro y hy
    exact ih _ (e ▸ appendStep hy k) y rfl

theorem accFunction (op : ParameterFreeReaders.Op) (t : Term) (e : List Value) (v : Value) (k : Stack) :
    Acc (Step op) (.ret v (.fn (.lam t e) k)) ↔ Acc (Step op) (.eval t (v::e) k) := by
 constructor
 · intro h; exact (h.inv .function).inv .beta
 · intro h; constructor; intro y hy; cases hy
   constructor; intro y hy; cases hy; exact h

noncomputable def totalReader (op : ParameterFreeReaders.Op) (c : Config) : ReturnTree Value := by
 classical
 exact if h : Acc (Step op) c then readerTree op c h else .leaf none

theorem totalReaderAcc {op c} (h : Acc (Step op) c) :
    totalReader op c=readerTree op c h := by
  classical
  unfold totalReader
  rw [dite_eq_left h]

theorem readerContinuationBeta (op : ParameterFreeReaders.Op) (t : Term) (e : List Value) (v : Value) :
    readerContinuation op (.fn (.lam t e) .done) v=totalReader op (.eval t (v::e) .done) := by
 classical
 by_cases h : Acc (Step op) (.ret v (.fn (.lam t e) .done))
 · unfold readerContinuation
   rw [dite_eq_left h]
   have hh := (accFunction op t e v .done).mp h
   rw [totalReaderAcc hh]
   rw [readerTreeNext h (d:=.call (.lam t e) v .done) rfl]
   exact readerTreeNext _ rfl
 · have hh : ¬Acc (Step op) (.eval t (v::e) .done) := fun h' => h ((accFunction op t e v .done).mpr h')
   unfold readerContinuation totalReader
   rw [dite_eq_right h,dite_eq_right hh]

/-- Exact physical CBV let/application of a literal lambda. The
reader tree of the body runs only when the value of the first
expression is ready; this is the actual tree graft. -/
theorem readerLet (op : ParameterFreeReaders.Op) (a b : Term) (e : List Value)
    (h : Acc (Step op) (.eval (.app (.lam b) a) e .done)) :
    readerTree op (.eval (.app (.lam b) a) e .done) h =
      (totalReader op (.eval a e .done)).graft
        (fun v=>totalReader op (.eval b (v::e) .done)) := by
  rw [readerTreeNext h (d:=.eval (.lam b) e (.arg a e .done)) rfl]
  rw [readerTreeNext _ (d:=.ret (.lam b e) (.arg a e .done)) rfl]
  rw [readerTreeNext _ (d:=.eval a e (.fn (.lam b e) .done)) rfl]
  let ha : Acc (Step op) (.eval a e (.fn (.lam b e) .done)) :=
    ((h.inv .app).inv .lam).inv .argument
  have hh := appendAccPull op (.eval a e .done) (.fn (.lam b e) .done) ha
  rw [totalReaderAcc hh]
  have hg := readerGraft hh (.fn (.lam b e) .done) ha
  change readerTree op (.eval a e (.fn (.lam b e) .done)) ha=_ at hg
  rw [hg]
  have eq : (readerContinuation op (.fn (.lam b e) .done))=
      fun v=>totalReader op (.eval b (v::e) .done) := by
    funext v; exact readerContinuationBeta op b e v
  rw [eq]

/-- Actual ignored draw used by all the padding/guard/port templates.
The target branch is precisely the body under the dummy value. -/
theorem tickTree (op : ParameterFreeReaders.Op) (t : Term) (e : List Value)
    (h : Acc (Step op) (.eval (.app (.lam t.weaken) .draw) e .done)) :
    readerTree op (.eval (.app (.lam t.weaken) .draw) e .done) h=
     .node (fun n=>totalReader op (.eval t.weaken (.num n::e) .done)) := by
  rw [readerLet]
  have hd : Acc (Step op) (.eval .draw e .done) :=
    appendAccPull op (.eval .draw e .done) (.fn (.lam t.weaken e) .done)
      (((h.inv .app).inv .lam).inv .argument)
  rw [totalReaderAcc hd,readerTreeDraw]
  change ReturnTree.node _=_
  apply congrArg ReturnTree.node
  funext n
  simp only [readerTreeDone,ReturnTree.graft]

#print axioms readerLet
#print axioms tickTree
end Aperture.Graded.Port.DirectReader
