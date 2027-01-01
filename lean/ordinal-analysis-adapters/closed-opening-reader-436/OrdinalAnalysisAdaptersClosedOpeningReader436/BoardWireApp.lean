import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardWireDirectedRaw
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem quietAppVar {op : ParameterFreeReaders.Op} {e : List Value} {t : Term} {i : Nat} {v : Value}
    (h : e[i]?=some v) :
    QuietPath op (.eval (.app (.lam t) (.var i)) e .done) (.call (.lam t e) v .done) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step (d:=.ret v (.fn (.lam t e) .done))
  · simp [head,privateNext,h]
  apply QuietPath.step rfl
  exact .refl _

theorem wireInvoke {op : ParameterFreeReaders.Op} {A : Form} (w : WireShape A) (dir : Bool)
    {e : List Value} {i : Nat} {v : Value} (h : e[i]?=some v) :
    QuietPath op (.eval (.app (wireRawDir w dir) (.var i)) e .done) (wireConfigDir w dir v e) := by
  rw [wireDirLambda]
  exact quietAppVar h

theorem padInvoke {op : ParameterFreeReaders.Op} (A : Form)
    {e : List Value} {i : Nat} {v : Value} (h : e[i]?=some v) :
    QuietPath op (.eval (.app (padRaw A) (.var i)) e .done) (.ret (padValue A e v) .done) := by
  rw [padBodyExact]
  exact (quietAppVar h).trans (quietPadValue op A e v)

theorem padLambdaInvoke {op : ParameterFreeReaders.Op} (A : Form) (t : Term) (e : List Value) :
    QuietPath op (.eval (.app (padRaw A) (.lam t)) e .done)
      (.ret (padValue A e (.lam t e)) .done) := by
  rw [padBodyExact]
  have hp : QuietPath op (.eval (.app (.lam (padBody A)) (.lam t)) e .done)
      (.call (.lam (padBody A) e) (.lam t e) .done) :=
    .step rfl (.step rfl (.step rfl (.step rfl (.step rfl (.refl _)))))
  exact hp.trans (quietPadValue op A e _)

theorem padPolyInvoke {op : ParameterFreeReaders.Op} (A : Form) (t : Term) (e : List Value) :
    QuietPath op (.eval (.app (padRaw A) (.gen t)) e .done)
      (.ret (padValue A e (.poly t e)) .done) := by
  rw [padBodyExact]
  have hp : QuietPath op (.eval (.app (.lam (padBody A)) (.gen t)) e .done)
      (.call (.lam (padBody A) e) (.poly t e) .done) :=
    .step rfl (.step rfl (.step rfl (.step rfl (.step rfl (.refl _)))))
  exact hp.trans (quietPadValue op A e _)

theorem padFunctionStart (op : ParameterFreeReaders.Op) (A : Form) (t : Term) (e : List Value)
    (i : Nat) (v : Value) (hv : e[i]?=some v) :
    QuietPath op (.eval (.app (.app (padRaw A) (.var i)) t) e .done)
      (.eval t e (.fn (padValue A e v) .done)) := by
  apply QuietPath.step rfl
  have hp := (padInvoke (op:=op) A hv).append (.arg t e .done)
  exact hp.trans (.step rfl (.refl _))

theorem localThenCall {m d : Nat} {op : ParameterFreeReaders.Op} {R S : Cell→Value→Prop}
    {p : Position} {t : Term} {e : List Value} (f : Value) (hp : localState p)
    (h : LocalSim m d op R p (.eval t e .done)) (k : List Frame)
    (h' : ∀ x v,R x v→LocalSim m d op S (.run x k) (.call f v .done)) :
    LocalSim m d op S (appendPhysical p k) (.eval t e (.fn f .done)) := by
  apply localCompose hp h k (.fn f .done)
  intro x v hr
  exact LocalSim.quiet (.step rfl (.refl _)) (h' x v hr)

theorem localPadLambda {m d : Nat} {op : ParameterFreeReaders.Op} {R : Cell→Value→Prop}
    {x : Cell} (A : Form) (t : Term) (e : List Value)
    (h : R x (padValue A e (.lam t e))) :
    LocalSim m d op R (.run x []) (.eval (.app (padRaw A) (.lam t)) e .done) :=
  LocalSim.quiet (padLambdaInvoke A t e) (localReturn h)

theorem localPadPoly {m d : Nat} {op : ParameterFreeReaders.Op} {R : Cell→Value→Prop}
    {x : Cell} (A : Form) (t : Term) (e : List Value)
    (h : R x (padValue A e (.poly t e))) :
    LocalSim m d op R (.run x []) (.eval (.app (padRaw A) (.gen t)) e .done) :=
  LocalSim.quiet (padPolyInvoke A t e) (localReturn h)

#print axioms localThenCall
end Aperture.Graded.Port.DirectReader
