import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardPadRaw
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def padBody : Form→Term
 | .out | .slot _ => .var 0
 | .arr a b => .lam (rawTick (rawLet
       (.app (.var 1) (.app (padRaw a) (.var 0)))
       (rawTick (.app (padRaw b) (.var 0)))))
 | .closed b | .fold b => .gen (.lam (rawTick (rawLet
       (.app (.spec (.var 1)) (.var 0))
       (rawTick (.app (padRaw b) (.var 0))))))

def padValue : Form→List Value→Value→Value
 | .out,_,v | .slot _,_,v => v
 | .arr a b,e,v => .lam (rawTick (rawLet
       (.app (.var 1) (.app (padRaw a) (.var 0)))
       (rawTick (.app (padRaw b) (.var 0))))) (v::e)
 | .closed b,e,v | .fold b,e,v => .poly (.lam (rawTick (rawLet
       (.app (.spec (.var 1)) (.var 0))
       (rawTick (.app (padRaw b) (.var 0)))))) (v::e)

theorem padBodyExact (A : Form) : padRaw A=.lam (padBody A) := by cases A <;> rfl

theorem quietPadValue (op : ParameterFreeReaders.Op) (A : Form) (e : List Value) (v : Value) :
    QuietPath op (.call (.lam (padBody A) e) v .done) (.ret (padValue A e v) .done) := by
  cases A <;> exact .step rfl (.step rfl (.refl _))

theorem QuietPath.accPush {op c d} (h : QuietPath op c d) (hd : Acc (Step op) d) : Acc (Step op) c := by
  induction h with
  | refl => exact hd
  | @step c d f he hp ih =>
    constructor
    intro y hy
    obtain ⟨i,hi⟩:=allStepsLabelled hy
    have hn := (headNextInfo op c d he).2.1
    have hi0 : i=0 := by
      have h := hi.2
      cases c with
      | eval t e k => cases t <;> first | exact h | exact False.elim (hn _ _ rfl)
      | _ => exact h
    subst i
    have eq := labelStepDet hi (private_label (headNextInfo op c d he).2.2)
    subst y
    exact ih hd

theorem totalReaderQuiet {op c d} (h : QuietPath op c d) :
    totalReader op c=totalReader op d := by
  classical
  by_cases hd : Acc (Step op) d
  · rw [totalReaderAcc (h.accPush hd),totalReaderAcc hd]
    exact h.treeEq _
  · have hc : ¬Acc (Step op) c := fun hc=>hd (h.acc hc)
    unfold totalReader
    rw [dite_eq_right hc,dite_eq_right hd]

theorem totalReaderPad (op : ParameterFreeReaders.Op) (A : Form) (e : List Value) (v : Value) :
    totalReader op (.call (.lam (padBody A) e) v .done)=.leaf (some (padValue A e v)) := by
  rw [totalReaderQuiet (quietPadValue op A e v),totalReaderRet]

theorem totalReaderLam (op : ParameterFreeReaders.Op) (t : Term) (e : List Value) :
    totalReader op (.eval (.lam t) e .done)=.leaf (some (.lam t e)) := by
  rw [totalReaderQuiet (.step rfl (.refl _) : QuietPath op (.eval (.lam t) e .done) (.ret (.lam t e) .done)),totalReaderRet]

theorem padApplyTree (op : ParameterFreeReaders.Op) (A : Form) (t : Term) (e : List Value)
    (h : Acc (Step op) (.eval (.app (padRaw A) t) e .done)) :
    readerTree op (.eval (.app (padRaw A) t) e .done) h=
      (totalReader op (.eval t e .done)).graft (fun v=>.leaf (some (padValue A e v))) := by
  rw [readerApp,padBodyExact]
  rw [totalReaderLam]
  change (totalReader op (.eval t e .done)).graft _ = _
  apply congrArg (ReturnTree.graft (totalReader op (.eval t e .done)))
  funext v
  exact totalReaderPad op A e v

#print axioms padApplyTree
end Aperture.Graded.Port.DirectReader
