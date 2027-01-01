import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLocalPayment
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree

theorem localLet {m d : Nat} {op : ParameterFreeReaders.Op} {R S : Cell→Value→Prop}
    {p : Position} {t u : Term} {e : List Value} (hp : localState p)
    (h : LocalSim m d op R p (.eval t e .done)) (k : List Frame)
    (h' : ∀ x v,R x v→LocalSim m d op S (.run x k) (.eval u (v::e) .done)) :
    LocalSim m d op S (appendPhysical p k) (.eval (rawLet t u) e .done) := by
  intro ha hb
  have aa := physicalAppendAccPull m d p k hp ha
  rw [physicalGraft aa hp k ha]
  change Sim S _ (readerTree op (.eval (.app (.lam u) t) e .done) hb)
  rw [readerLet op t u e hb]
  have ab' : Acc (Step op) (.eval t e (.fn (.lam u e) .done)) :=
    (((hb.inv .app).inv .lam).inv .argument)
  have ab := appendAccPull op (.eval t e .done) (.fn (.lam u e) .done) ab'
  rw [totalReaderAcc ab]
  apply Sim.graftOnReturns (h aa ab)
  intro x v hr hs ht
  have ax := physicalReturnAcc aa hp k ha x hs
  have av := returnContinuationAcc ab (.fn (.lam u e) .done) ab' v ht
  have av' := (accFunction op u e v .done).mp av
  unfold physicalContinuation
  rw [dite_eq_left ax,totalReaderAcc av']
  exact h' x v hr ax av'

/-- A physical transport has just its one paid instruction. The
supplied relation transformer is the exact pad value operation,
which returns its wrapper without querying. -/
theorem localTransport {m d : Nat} {op : ParameterFreeReaders.Op} {R : Cell→Value→Prop}
    (stable : Stable R) (x : Cell) (v : Value) (h : Nat) (l : Link) (dir : Bool)
    (A : Form) (e : List Value)
    (hr : R (.guard h l dir x) (padValue A (v::e) v)) :
    LocalSim m d op R (.run x [.transport h l dir])
      (.eval (rawTick (.app (padRaw A) (.var 0))) (v::e) .done) := by
  apply localPay stable
  intro a ha
  change LocalSim m d op R (.run (.guard h l dir x) [])
    (.eval (.app (padRaw A) (.var 0)) (v::e) .done)
  intro hp hc
  rw [physicalTreeReturn,padApplyTree,totalReaderVar op (v::e) 0 v rfl]
  exact ⟨_,hr,.refl _⟩

/-- Readback of an already evaluated argument in the exact
arrow guard body; the computation is precisely the old function
applied to the recursively padded argument. -/
theorem arrowGuardArgument (op : ParameterFreeReaders.Op) (A : Form) (a f : Value) (e : List Value)
    (h : Acc (Step op) (.eval (.app (.var 1) (.app (padRaw A) (.var 0))) (a::f::e) .done)) :
    ∃ hc : Acc (Step op) (.call f (padValue A (a::f::e) a) .done),
    readerTree op (.eval (.app (.var 1) (.app (padRaw A) (.var 0))) (a::f::e) .done) h=
        readerTree op _ hc := by
  have he : QuietPath op (.eval (.app (.var 1) (.app (padRaw A) (.var 0))) (a::f::e) .done)
      (.eval (.app (padRaw A) (.var 0)) (a::f::e) (.fn f .done)) :=
    .step rfl (.step rfl (.step rfl (.refl _)))
  have hp := padBodyExact A
  let ep := a::f::e
  have hprefix : QuietPath op (.eval (.app (padRaw A) (.var 0)) ep (.fn f .done))
      (.call (.lam (padBody A) ep) a (.fn f .done)) := by
    rw [hp]
    exact .step rfl (.step rfl (.step rfl (.step rfl (.step rfl (.refl _)))))
  have hpad := (quietPadValue op A ep a).append (.fn f .done)
  have hpath := he.trans (hprefix.trans (hpad.trans (.step rfl (.refl _))))
  exact ⟨hpath.acc h,hpath.treeEq h⟩

#print axioms localLet
#print axioms localTransport
#print axioms arrowGuardArgument
end Aperture.Graded.Port.DirectReader
