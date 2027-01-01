import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardNumeralValue
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem graftAssoc {A B C : Type} (p : ReturnTree A) (f : A→ReturnTree B) (g : B→ReturnTree C) :
    (p.graft f).graft g = p.graft (fun a=>(f a).graft g) := by
  induction p with
  | leaf oa => cases oa <;> rfl
  | node xs ih =>
    change ReturnTree.node _=ReturnTree.node _
    exact congrArg ReturnTree.node (funext ih)

theorem terminalizeErase (p : ReturnTree Cell) : (terminalize p).erase=p.erase := by
  induction p with
  | leaf oa => cases oa <;> rfl
  | node xs ih =>
    change Aperture.Tree.node _=Aperture.Tree.node _
    exact congrArg Aperture.Tree.node (funext ih)

theorem terminalLet {m d : Nat} {op : ParameterFreeReaders.Op} {R : Cell→Value→Prop}
    {p : Position} {t u : Term} {e : List Value} (hp : localState p)
    (h : LocalSim m d op R p (.eval t e .done)) (k : List Frame)
    (h' : ∀ x v,R x v→LocalEndSim m d op (.run x k) (.eval u (v::e) .done)) :
    LocalEndSim m d op (appendPhysical p k) (.eval (rawLet t u) e .done) := by
  intro ha hb
  have aa := physicalAppendAccPull m d p k hp ha
  rw [physicalGraft aa hp k ha]
  unfold terminalize
  rw [graftAssoc]
  change Sim _ _ (readerTree op (.eval (.app (.lam u) t) e .done) hb)
  rw [readerLet op t u e hb]
  have ab' : Acc (Step op) (.eval t e (.fn (.lam u e) .done)) :=
    (((hb.inv .app).inv .lam).inv .argument)
  have ab := appendAccPull op (.eval t e .done) (.fn (.lam u e) .done) ab'
  rw [totalReaderAcc ab]
  apply Sim.graftOnReturns (h aa ab)
  intro x v hh hs ht
  have ax := physicalReturnAcc aa hp k ha x hs
  have av := returnContinuationAcc ab (.fn (.lam u e) .done) ab' v ht
  have av' := (accFunction op u e v .done).mp av
  unfold physicalContinuation
  rw [dite_eq_left ax,totalReaderAcc av']
  exact h' x v hh ax av'

theorem LocalEndSim.quiet {m d : Nat} {op : ParameterFreeReaders.Op}
    {p : Position} {c c' : Config} (q : QuietPath op c c') (h : LocalEndSim m d op p c') :
    LocalEndSim m d op p c := by
  intro hp hc
  rw [q.treeEq hc]
  exact h hp (q.acc hc)

theorem relatedObserveExtended (m d : Nat) (op : ParameterFreeReaders.Op) (Q : SlotBank)
    (x : Cell) (v : Value) (e : List Value) (hr : Related m d op .out 0 Q x v) :
    LocalEndSim m d op (.run x [.observe]) (.eval observerRaw (v::e) .done) := by
  have hm : ConfigMatch (.eval observerRaw [v] .done) (.eval observerRaw (v::e) .done) := by
    have eq : observerRaw.rename (headRen e)=observerRaw := rfl
    rw [←eq]
    -- only rename the target occurrence, not the original source
    exact .eval (headRen e) (headEnvMatch v e) .done
  exact (relatedObserve m d op Q x v hr).transport hm

theorem queryLetTree (op : ParameterFreeReaders.Op) (u : Term) (e : List Value)
    (h : Acc (Step op) (.eval (rawLet .draw u) e .done)) :
    readerTree op (.eval (rawLet .draw u) e .done) h=
      .node (fun n=>readerTree op (.eval u (.num n::e) .done)
        ((((((h.inv .app).inv .lam).inv .argument).inv (.draw (n:=n))).inv .function).inv .beta)) := by
  unfold rawLet at h ⊢
  rw [readerTreeNext _ (d:=.eval (.lam u) e (.arg .draw e .done)) rfl,
    readerTreeNext _ (d:=.ret (.lam u e) (.arg .draw e .done)) rfl,
    readerTreeNext _ (d:=.eval .draw e (.fn (.lam u e) .done)) rfl,
    readerTreeDraw]
  apply congrArg ReturnTree.node
  funext n
  change readerTree op (.ret (.num n) (.fn (.lam u e) .done)) _=_
  rw [readerTreeNext _ (d:=.call (.lam u e) (.num n) .done) rfl]
  exact readerTreeNext _ rfl

#print axioms terminalLet
#print axioms relatedObserveExtended
end Aperture.Graded.Port.DirectReader
