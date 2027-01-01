import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardBuildFeed
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem stuckAcc {op c} (h : head op c=.stuck) : Acc (Step op) c := by
  obtain ⟨_,hn,hp⟩:=headStuck op c h
  constructor
  intro d hd
  obtain ⟨i,hi⟩:=allStepsLabelled hd
  have he := label_computes hi
  unfold ParameterFreeReaders.next at he
  split at he
  · exact False.elim (hn _ _ rfl)
  · split at he <;> simp_all

theorem readerAppendAccPush {op c} (h : Acc (Step op) c) (k : Stack)
    (hk : ∀ v,HasReturn (readerTree op c h) v→Acc (Step op) (.ret v k)) :
    Acc (Step op) (appendConfig c k) := by
  induction h with
  | intro c hh ih =>
    cases e : head op c with
    | done v =>
      have hcv:=headDone op c v e
      subst c
      exact hk v (by rw [readerTreeDone]; exact .refl _)
    | draw es s =>
      have hcv:=headDraw op c es s e
      subst c
      constructor
      intro y hy
      change Step op y (.eval .draw es (appendStack s k)) at hy
      cases hy
      rename_i n
      exact ih _ (.draw (n:=n)) (fun v hv=>hk v (by rw [readerTreeDraw]; exact .next _ n hv))
    | next d =>
      have hd := ih _ (headNext op c d e) (fun v hv=>hk v (by rw [readerTreeNext _ e]; exact hv))
      exact (QuietPath.step (headAppendNext e k) (.refl _)).accPush hd
    | stuck => exact stuckAcc (stuckAppend e k)

theorem quietArgumentCall {op : ParameterFreeReaders.Op} {t : Term} {e : List Value} {w : Value}
    (h : QuietPath op (.eval t e .done) (.ret w .done)) (f : Value) :
    QuietPath op (.ret f (.arg t e .done)) (.call f w .done) :=
  .step rfl ((h.append (.fn f .done)).trans (.step rfl (.refl _)))

/-- An independently quiet default argument can be moved across the
actual opening prefix. It is not a hidden CBV computation or choice:
the exact function return is followed by the same call in both
executions. -/
theorem openArgTransfer {op : ParameterFreeReaders.Op} {v w : Value} {t : Term} {e : List Value}
    (hq : QuietPath op (.eval t e .done) (.ret w .done))
    (h : Acc (Step op) (.ret v (.opening (.arg t e .done)))) :
    ∃ hc : Acc (Step op) (openCall v w),
      readerTree op (.ret v (.opening (.arg t e .done))) h=readerTree op (openCall v w) hc := by
  let c := Config.ret v (.opening .done)
  let k := Stack.arg t e .done
  let k' := Stack.arg (.var 0) [w] .done
  have hc := appendAccPull op c k h
  have hq' : QuietPath op (.eval (.var 0) [w] .done) (.ret w .done) := quietVariable rfl
  have hnew := readerAppendAccPush hc k' (fun f hf=>
    (quietArgumentCall hq' f).accPush ((quietArgumentCall hq f).acc (returnContinuationAcc hc k h f hf)))
  refine ⟨hnew,?_⟩
  have hg := readerGraft hc k h
  have hg' := readerGraft hc k' hnew
  change readerTree op (.ret v (.opening (.arg t e .done))) h=_ at hg
  change readerTree op (openCall v w) hnew=_ at hg'
  rw [hg,hg']
  apply graftCongr
  intro f hf
  have ha := returnContinuationAcc hc k h f hf
  have hb := returnContinuationAcc hc k' hnew f hf
  unfold readerContinuation
  rw [dite_eq_left ha,dite_eq_left hb]
  exact ((quietArgumentCall hq f).treeEq ha).trans ((quietArgumentCall hq' f).treeEq hb).symm

theorem openingStart (op : ParameterFreeReaders.Op) (F : Form) (t : Term) (v : Value) (e : List Value) :
    QuietPath op (.eval (.app (.spec (.app (padRaw F) (.var 0))) t) (v::e) .done)
      (.ret (padValue F (v::e) v) (.opening (.arg t (v::e) .done))) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact (padInvoke (op:=op) F (e:=v::e) (i:=0) rfl).append (.opening (.arg t (v::e) .done))

theorem openingLocal {m d : Nat} {op : ParameterFreeReaders.Op} {R : Cell→Value→Prop}
    {p : Position} (F : Form) (v w : Value) (e : List Value) (t : Term)
    (hq : QuietPath op (.eval t (v::e) .done) (.ret w .done))
    (h : LocalSim m d op R p (openCall (padValue F (v::e) v) w)) :
    LocalSim m d op R p (.eval (.app (.spec (.app (padRaw F) (.var 0))) t) (v::e) .done) := by
  apply LocalSim.quiet (openingStart op F t v e)
  intro hp hc
  obtain ⟨ha,he⟩:=openArgTransfer hq hc
  rw [he]
  exact h hp ha

#print axioms openArgTransfer
end Aperture.Graded.Port.DirectReader
