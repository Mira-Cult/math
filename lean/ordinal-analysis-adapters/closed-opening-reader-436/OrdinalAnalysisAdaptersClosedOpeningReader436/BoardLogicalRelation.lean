import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardMenuSimulation
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardPhysicalFrames
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree

/-- Every actual local simulation is quantified over accessible
instances of its two concrete machines. This avoids any requirement
that arbitrary values supplied to a type variable carry a typing
derivation. Actual accessibility is threaded from the admitted whole
run and the local-frame pullback lemmas. -/
def LocalSim (m d : Nat) (op : ParameterFreeReaders.Op)
    (R : Cell→Value→Prop) (p : Position) (c : Config) : Prop :=
  ∀ (hp : Acc (Edge (board m d)) p) (hc : Acc (Step op) c),
      Sim R (physicalTree m d p hp) (readerTree op c hc)

def terminalize (p : ReturnTree Cell) : ReturnTree Cell := p.graft (fun _=>.leaf none)

def LocalEndSim (m d : Nat) (op : ParameterFreeReaders.Op)
    (p : Position) (c : Config) : Prop :=
  ∀ (hp : Acc (Edge (board m d)) p) (hc : Acc (Step op) c),
    Sim (fun _ _=>True) (terminalize (physicalTree m d p hp)) (readerTree op c hc)

def Stable (R : Cell→Value→Prop) : Prop :=
  ∀ x v w,R x v→ValMatch v w→R x w

def SlotBank := Nat→Cell→Value→Prop

def extendSlots (R : Cell→Value→Prop) (Q : SlotBank) : SlotBank
 | 0 => R
 | i+1 => Q i

def openCall (v w : Value) : Config :=
  .ret v (.opening (.arg (.var 0) [w] .done))

/-- Finite recursion on the *unsubstituted* physical form. In a closed
binder we quantify over an arbitrary stable relation on payloads,
not a recursive evaluation of the instantiated larger form. -/
def Related (m d : Nat) (op : ParameterFreeReaders.Op) :
    Form→Nat→SlotBank→Cell→Value→Prop
 | .out,r,_,x,v =>
   ∀ u,atom x=some (0,r,u) →
     u=.endMark ∨ ∃ f,u=.gate f ∧
       LocalEndSim m d op (.run .dot [.ask f]) (.call v (.num 0) .done)
 | .slot i,_,Q,x,v =>
   ∀ u,atom x=some (0,i,u)→Q i u v
 | .arr a b,r,Q,x,v =>
   ∀ y w,Related m d op a r Q y w →
      LocalSim m d op (Related m d op b r Q) (.run y [.call x]) (.call v w .done)
 | .closed b,r,Q,x,v | .fold b,r,Q,x,v =>
   ∀ (R : Cell→Value→Prop),Stable R → ∀ w,
     LocalSim m d op (Related m d op b (r+1) (extendSlots R Q))
          (.run x [.opening]) (openCall v w)

theorem LocalSim.transport {m d op R p c c'} (h : LocalSim m d op R p c)
    (hm : ConfigMatch c c') (hs : Stable R) :
    LocalSim m d op R p c' := by
  intro hp hc'
  have hc := hm.accPull hc'
  exact Sim.relate (Sim.trans (h hp hc) (hm.readerSimulation hc hc'))
    (fun x w ht => by obtain ⟨v,hv,hm⟩:=ht; exact hs _ _ _ hv hm)

theorem LocalEndSim.transport {m d op p c c'} (h : LocalEndSim m d op p c)
    (hm : ConfigMatch c c') : LocalEndSim m d op p c' := by
  intro hp hc'
  have hc := hm.accPull hc'
  exact Sim.relate (Sim.trans (h hp hc) (hm.readerSimulation hc hc')) (fun _ _ _=>trivial)

theorem stableTrivial : Stable (fun _ _=>True) := by intro x v w h hv; trivial

theorem stableExtend {R : Cell→Value→Prop} {Q : SlotBank} (hR : Stable R)
    (hQ : ∀ i,Stable (Q i)) : ∀ i,Stable (extendSlots R Q i) := by
  intro i
  cases i with
  | zero => exact hR
  | succ i => exact hQ i

theorem openCallMatch {v v' w : Value} (h : ValMatch v v') :
    ConfigMatch (openCall v w) (openCall v' w) :=
  .ret h (.opening (.arg id (EnvMatch.refl [w]) .done))

/-- Related payloads tolerate all actual closure renamings generated
by let-binding, ignored draws, lambda closure and menu iteration. -/
theorem relatedStable (m d : Nat) (op : ParameterFreeReaders.Op) (A : Form) (r : Nat)
    (Q : SlotBank) (hQ : ∀ i,Stable (Q i)) : Stable (Related m d op A r Q) := by
  induction A generalizing r Q with
  | out =>
    intro x v w h hv u hu
    rcases h u hu with h|⟨f,hf,hs⟩
    · exact .inl h
    · exact .inr ⟨f,hf,hs.transport (.call hv (.same _) .done)⟩
  | slot i =>
    intro x v w h hv u hu
    exact hQ i u v w (h u hu) hv
  | arr a b ia ib =>
    intro x v w h hv y z hy
    exact (h y z hy).transport (.call hv (.same _) .done) (ib r Q hQ)
  | closed b ih | fold b ih =>
    intro x v w h hv R hR z
    exact (h R hR z).transport (openCallMatch hv) (ih (r+1) (extendSlots R Q) (stableExtend hR hQ))

theorem Stable.many {R : Cell→Value→Prop} (h : Stable R) {x v w} (hr : R x v)
    (hm : ValSteps v w) : R x w := by
  induction hm with
  | refl => exact hr
  | next _ hm ih => exact h _ _ _ ih hm

#print axioms relatedStable
end Aperture.Graded.Port.DirectReader
