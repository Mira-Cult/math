import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardPadEvaluation
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem tickBodyAcc (op : ParameterFreeReaders.Op) (t : Term) (e : List Value)
    (h : Acc (Step op) (.eval (rawTick t) e .done)) :
    Acc (Step op) (.eval t e .done) := by
  have ha : Acc (Step op) (.eval t.weaken (.num 0::e) .done) :=
    (((((h.inv .app).inv .lam).inv .argument).inv (.draw (n:=0))).inv .function).inv .beta
  exact (ConfigMatch.eval Nat.succ (EnvMatch.weaken _ _) .done).accPull ha

/-- Each legal physical action is paid by the actual discarded query.
The proof of its child may use all actual accessibility hypotheses
but no unrelated program termination. -/
theorem localPay {m d : Nat} {op : ParameterFreeReaders.Op} {R : Cell→Value→Prop}
    (stable : Stable R) (x : Cell) (k : List Frame) (o : Frame) (t : Term) (e : List Value)
    (h : ∀ a,legalDigit a o=true →
      LocalSim m d op R (step (board m d) x k a o) (.eval t e .done)) :
    LocalSim m d op R (.run x (o::k)) (.eval (rawTick t) e .done) := by
  intro hp ha
  have ht := tickBodyAcc op t e ha
  rw [physicalTreeNext]
  apply Sim.relate (tickSimulation t e ht ha (p:=fun a=>
      if legalDigit a o then physicalTree m d (step (board m d) x k a o) (hp.inv (.move x k o a))
      else .leaf none) ?_) (fun x w hw=>by
    obtain ⟨v,hv,hm⟩:=hw
    exact stable _ _ _ hv hm)
  intro a
  by_cases he : legalDigit a o=true
  · simp only [he,ite_true]
    exact h a he (hp.inv (.move x k o a)) ht
  · simp only [he]
    trivial

theorem localBlocked {m d : Nat} {op : ParameterFreeReaders.Op} {R : Cell→Value→Prop} {c} :
    LocalSim m d op R .blocked c := by
  intro hp hc
  rw [physicalTreeBlocked]
  trivial

theorem localReturn {m d : Nat} {op : ParameterFreeReaders.Op} {R : Cell→Value→Prop}
    {x : Cell} {v : Value} (hr : R x v) :
    LocalSim m d op R (.run x []) (.ret v .done) := by
  intro hp hc
  rw [physicalTreeReturn,readerTreeDone]
  exact ⟨v,hr,.refl _⟩

theorem LocalSim.quiet {m d : Nat} {op : ParameterFreeReaders.Op} {R : Cell→Value→Prop}
    {p : Position} {c c' : Config} (q : QuietPath op c c') (h : LocalSim m d op R p c') :
    LocalSim m d op R p c := by
  intro hp hc
  rw [q.treeEq hc]
  exact h hp (q.acc hc)

theorem localMenu {Γ : List Ty} {A : Ty} {m d : Nat} {op : ParameterFreeReaders.Op}
    {R : Cell→Value→Prop} (stable : Stable R) (x : Cell) (k : List Frame) (o : Frame)
    (xs : List (Checked Γ A)) (fallback : Checked Γ A) (e : List Value) (choose : Nat→Nat)
    (h : ∀ a,legalDigit a o=true →
      LocalSim m d op R (step (board m d) x k a o) (.eval (xs[choose a]?.getD fallback).term e .done)) :
    LocalSim m d op R (.run x (o::k)) (.eval (chooseMenu xs fallback).term e .done) := by
  intro hp hc
  obtain ⟨q,hq,hs⟩:=chooseMenuSimulation xs fallback op e hc
  rw [physicalTreeNext,hq]
  apply Sim.pay choose
  intro a
  by_cases ha : legalDigit a o=true
  · simp only [ha,ite_true]
    -- The selected expression is accessible because the actual menu
    -- prefix reaches its renamed counterpart. Expose that fact via
    -- the constructive selection proof, not from Sim alone.
    let ts := xs.map (fun x=>x.weaken .nat)
    let f := fallback.weaken .nat
    let n := choose a
    let body := (selectList (top trivial) ts f).term
    have ha' : Acc (Step op) (.eval body (.num n::e) .done) :=
      (((((hc.inv .app).inv .lam).inv .argument).inv (.draw (n:=n))).inv .function).inv .beta
    have hn : QuietPath op (.eval (.var 0) (.num n::e) .done) (.ret (.num n) .done) := .step rfl (.refl _)
    obtain ⟨c,hsel,hm⟩:=selectRawSelect hn (ts.map Checked.term) f.term
    have hbody : body=selectRaw (.var 0) (ts.map Checked.term) f.term := selectRawExact _ _ _
    rw [←hbody] at hsel
    have eq : ((ts.map Checked.term)[n]?.getD f.term)=((xs[n]?.getD fallback).term).weaken := by
      unfold ts f
      simp only [List.map_map,List.getElem?_map]
      cases xs[n]? <;> rfl
    rw [eq] at hm
    have mm := (MatchSteps.one (.eval Nat.succ (EnvMatch.weaken e (.num n)) .done)).trans hm
    have ac := mm.accPull (hsel.acc ha')
    have hs' := hs n
    rw [totalReaderAcc ac] at hs'
    exact Sim.relate (Sim.trans (h a ha (hp.inv (.move x k o a)) ac) hs')
      (fun x w h=>by obtain ⟨v,hv,hm⟩:=h; exact stable.many hv hm)
  · simp only [ha]
    trivial

#print axioms localPay
#print axioms localMenu
end Aperture.Graded.Port.DirectReader
