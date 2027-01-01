import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderRenameTree
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree

theorem accArgument {op : ParameterFreeReaders.Op} {f : Value} {x : Term} {e : List Value} {k : Stack} :
    Acc (Step op) (.ret f (.arg x e k)) ↔ Acc (Step op) (.eval x e (.fn f k)) := by
 constructor
 · exact fun h=>h.inv .argument
 · intro h
   constructor
   intro d hd
   cases hd
   exact h

theorem accCall {op : ParameterFreeReaders.Op} {f v : Value} {k : Stack} :
    Acc (Step op) (.ret v (.fn f k)) ↔ Acc (Step op) (.call f v k) := by
 constructor
 · exact fun h=>h.inv .function
 · intro h
   constructor
   intro d hd
   cases hd
   exact h

theorem continuationCall (op : ParameterFreeReaders.Op) (f v : Value) :
    readerContinuation op (.fn f .done) v = totalReader op (.call f v .done) := by
 classical
 by_cases h : Acc (Step op) (.ret v (.fn f .done))
 · unfold readerContinuation
   rw [dite_eq_left h,totalReaderAcc (accCall.mp h)]
   exact readerTreeNext _ rfl
 · have hh : ¬Acc (Step op) (.call f v .done) := fun h' => h (accCall.mpr h')
   unfold readerContinuation totalReader
   rw [dite_eq_right h,dite_eq_right hh]

theorem continuationArgument (op : ParameterFreeReaders.Op) (x : Term) (e : List Value) (f : Value)
    (h : Acc (Step op) (.ret f (.arg x e .done))) :
    readerContinuation op (.arg x e .done) f =
      (totalReader op (.eval x e .done)).graft (fun v=>totalReader op (.call f v .done)) := by
 classical
 unfold readerContinuation
 rw [dite_eq_left h,readerTreeNext _ (d:=.eval x e (.fn f .done)) rfl]
 let ha := accArgument.mp h
 have hh := appendAccPull op (.eval x e .done) (.fn f .done) ha
 rw [totalReaderAcc hh]
 have hg := readerGraft hh (.fn f .done) ha
 change readerTree op (.eval x e (.fn f .done)) ha=_ at hg
 rw [hg]
 exact congrArg _ (funext (continuationCall op f))

/-- Only actual returned values are relevant to equality of grafts. -/
def HasReturn {A : Type} (p : ReturnTree A) (a : A) : Prop :=
  Desc (.leaf (some a)) p

theorem graftCongr {A B : Type} (p : ReturnTree A) (f g : A→ReturnTree B)
    (h : ∀ a,HasReturn p a→f a=g a) : p.graft f=p.graft g := by
 induction p with
 | leaf oa =>
   cases oa with
   | none => rfl
   | some a => exact h a (.refl _)
 | node xs ih =>
   change ReturnTree.node _=ReturnTree.node _
   apply congrArg ReturnTree.node
   funext i
   exact ih i (fun a ha=>h a (.next xs i ha))

/-- Returned values really reach the indicated continuation in the
appended actual machine, even with private steps suppressed. -/
theorem returnContinuationAcc {op c} (h : Acc (Step op) c) (k : Stack)
    (ha : Acc (Step op) (appendConfig c k)) (v : Value) :
    HasReturn (readerTree op c h) v → Acc (Step op) (.ret v k) := by
 induction h with
 | intro c hh ih =>
   cases e : head op c with
   | done w =>
     have hcv:=headDone op c w e
     subst c
     rw [readerTreeDone]
     intro hr
     cases hr
     exact ha
   | draw es s =>
     have hcv:=headDraw op c es s e
     subst c
     rw [readerTreeDraw]
     intro hr
     cases hr with
     | next f i hd =>
       exact ih _ (.draw (n:=i)) (ha.inv (.draw (n:=i))) hd
   | next d =>
     rw [readerTreeNext _ e]
     exact ih _ (headNext op c d e) (ha.inv (appendStep (headNext op c d e) k))
   | stuck =>
     rw [readerTreeStuck _ e]
     intro hr
     cases hr

theorem readerApp (op : ParameterFreeReaders.Op) (f x : Term) (e : List Value)
    (h : Acc (Step op) (.eval (.app f x) e .done)) :
    readerTree op (.eval (.app f x) e .done) h =
      (totalReader op (.eval f e .done)).graft (fun vf=>
        (totalReader op (.eval x e .done)).graft (fun vx=>totalReader op (.call vf vx .done))) := by
 rw [readerTreeNext _ (d:=.eval f e (.arg x e .done)) rfl]
 let ha := h.inv .app
 have hf := appendAccPull op (.eval f e .done) (.arg x e .done) ha
 rw [totalReaderAcc hf]
 have hg := readerGraft hf (.arg x e .done) ha
 change readerTree op (.eval f e (.arg x e .done)) ha=_ at hg
 rw [hg]
 apply graftCongr
 intro v hv
 exact continuationArgument op x e v (returnContinuationAcc hf _ ha v hv)

#print axioms readerApp
#print axioms returnContinuationAcc
end Aperture.Graded.Port.DirectReader
