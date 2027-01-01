import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardTerminalCompose
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

abbrev PortCallback := Form.arr Form.numeral .out

def portArgRaw : Term := .app (padRaw Form.numeral) (.app numMakerRaw (.var 0))
def portCallRaw : Term := .app (.app (padRaw PortCallback) (.var 2)) portArgRaw
def portReturnedRaw : Term := rawLet portCallRaw observerRaw
def portGateRaw : Term := .lam (rawLet .draw portReturnedRaw)
def portRequestRaw : Term := .lam (rawTick portGateRaw)

theorem portRequestExact : rawPortRequest.term=portRequestRaw := by
  simp [rawPortRequest,portRequestRaw,portGateRaw,portReturnedRaw,portCallRaw,portArgRaw,
    PortCallback,observerRaw,Checked.lam,Checked.tick,Checked.app,Checked.appendEnv,
    Checked.top,Checked.var,Checked.letIn,Checked.weaken,Checked.draw,
    padRawExact,rawTick,rawLet,observe,Checked.num,numeralMakerExact]

theorem numMakerInvoke (op : ParameterFreeReaders.Op) (n : Nat) (e : List Value) :
    QuietPath op (.eval (.app numMakerRaw (.var 0)) (.num n::e) .done)
       (.ret (.poly numOpenRaw (.num n::.num n::e)) .done) := by
  change QuietPath op (.eval (.app (.lam (.gen numOpenRaw)) (.var 0)) (.num n::e) .done) _
  exact (quietAppVar (op:=op) (t:=.gen numOpenRaw) (e:=.num n::e) (i:=0) rfl).trans
    (.step rfl (.step rfl (.refl _)))

theorem portArgStart (op : ParameterFreeReaders.Op) (n : Nat) (e : List Value) :
    QuietPath op (.eval portArgRaw (.num n::e) .done)
      (.ret (padValue Form.numeral (.num n::e) (.poly numOpenRaw (.num n::.num n::e))) .done) := by
  unfold portArgRaw
  rw [padBodyExact]
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  have h := (numMakerInvoke op n e).append (.fn (.lam (padBody Form.numeral) (.num n::e)) .done)
  exact h.trans (.step rfl (quietPadValue op Form.numeral _ _))

theorem portCallStart (op : ParameterFreeReaders.Op) (n : Nat) (dummy f : Value) (e : List Value) :
    QuietPath op (.eval portCallRaw (.num n::dummy::f::e) .done)
      (.call (padValue PortCallback (.num n::dummy::f::e) f)
        (padValue Form.numeral (.num n::dummy::f::e) (.poly numOpenRaw (.num n::.num n::dummy::f::e))) .done) := by
  have hs := padFunctionStart op PortCallback portArgRaw (.num n::dummy::f::e) 2 f rfl
  exact hs.trans (((portArgStart op n (dummy::f::e)).append (.fn (padValue PortCallback (.num n::dummy::f::e) f) .done)).trans
    (.step rfl (.refl _)))

theorem gateSimulation (m d : Nat) (op : ParameterFreeReaders.Op) (Q : SlotBank)
    (stable : ∀ i,Stable (Q i)) (x : Cell) (f : Value) (e : List Value)
    (hf : Related m d op PortCallback 0 Q x f) :
    LocalEndSim m d op (.run .dot [.ask x]) (.call (.lam (bodyRaw portGateRaw) (f::e)) (.num 0) .done) := by
  apply LocalEndSim.quiet (.step rfl (.refl _) : QuietPath op
    (.call (.lam (bodyRaw portGateRaw) (f::e)) (.num 0) .done)
    (.eval (rawLet .draw portReturnedRaw) (.num 0::f::e) .done))
  intro hp hc
  rw [physicalTreeNext,queryLetTree op portReturnedRaw (.num 0::f::e) hc]
  change Sim (fun _ _=>True) (.node _) (.node _)
  apply Sim.pay id
  intro n
  let ep := .num n::(.num 0)::f::e
  let num := padValue Form.numeral ep (.poly numOpenRaw (.num n::ep))
  have hn : Related m d op Form.numeral 0 Q (wrap d (.num n true)) num :=
    relatedWrap (z:=0) (by decide) stable (relatedNumeral m d op 0 Q stable n ep) ep
  have hw := relatedWrap (z:=0) (by decide : PortCallback.fits 0) stable hf ep
  have hcall : LocalSim m d op (Related m d op .out 0 Q)
      (.run (wrap d (.num n true)) [.call (wrap d x)]) (.eval portCallRaw ep .done) :=
    LocalSim.quiet (portCallStart op n (.num 0) f e) (hw _ _ hn)
  have hobs (y : Cell) (v : Value) (hy : Related m d op .out 0 Q y v) :
      LocalEndSim m d op (.run y [.observe]) (.eval observerRaw (v::ep) .done) :=
    relatedObserveExtended m d op Q y v ep hy
  have hm := terminalLet (by simp [localState,localOp]) hcall [.observe] hobs
  exact hm (hp.inv (.move .dot [] (.ask x) n))
    ((((((hc.inv .app).inv .lam).inv .argument).inv (.draw (n:=n))).inv .function).inv .beta)

theorem relatedRawPort (m d : Nat) (op : ParameterFreeReaders.Op) (Q : SlotBank)
    (stable : ∀ i,Stable (Q i)) (e : List Value) :
    Related m d op Form.request 0 Q .dot (.lam (bodyRaw portRequestRaw) e) := by
  intro x f hf
  apply LocalSim.quiet (.step rfl (.refl _) : QuietPath op
    (.call (.lam (bodyRaw portRequestRaw) e) f .done) (.eval (rawTick portGateRaw) (f::e) .done))
  apply localPay (relatedStable m d op .out 0 Q stable)
  intro digit hd
  change LocalSim m d op (Related m d op .out 0 Q) (.run (wrap d (.tag 0 0 (.gate x))) [])
    (.eval portGateRaw (f::e) .done)
  have hrel : Related m d op .out 0 Q (wrap d (.tag 0 0 (.gate x))) (.lam (bodyRaw portGateRaw) (f::e)) := by
    intro u hu
    have he := (wrapZero d _ 0 u).mp hu
    simp [atom] at he
    subst u
    exact .inr ⟨x,rfl,gateSimulation m d op Q stable x f e hf⟩
  exact LocalSim.quiet (.step rfl (.refl _)) (localReturn hrel)

theorem relatedRawGround (m d : Nat) (op : ParameterFreeReaders.Op) (Q : SlotBank) (e : List Value) :
    Related m d op .out 0 Q .dot (.lam (.num 0) e) := by
  intro u hu
  simp [atom] at hu
  exact .inl hu.symm

#print axioms gateSimulation
#print axioms relatedRawPort
end Aperture.Graded.Port.DirectReader
