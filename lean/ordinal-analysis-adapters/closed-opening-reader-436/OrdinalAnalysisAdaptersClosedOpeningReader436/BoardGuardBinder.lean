import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardGuardArrow
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def headRen (tail : List Value) (i : Nat) : Nat := if i=0 then 0 else i+tail.length

theorem headEnvMatch (w : Value) (tail : List Value) : EnvMatch (headRen tail) [w] (w::tail) := by
  constructor
  · intro i hi
    cases i with
    | zero => simp at hi
    | succ i =>
      simp [headRen]
      omega
  · intro i v hi
    cases i with
    | zero =>
      cases hi
      exact ⟨w,rfl,.same _⟩
    | succ i => simp at hi

theorem openCallExtended (v w : Value) (tail : List Value) :
    ConfigMatch (openCall v w) (.ret v (.opening (.arg (.var 0) (w::tail) .done))) :=
  .ret (.same _) (.opening (.arg (headRen tail) (headEnvMatch w tail) .done))

theorem binderGuardArgument (op : ParameterFreeReaders.Op) (v w : Value) (e : List Value) :
    QuietPath op (.eval (.app (.spec (.var 1)) (.var 0)) (w::v::e) .done)
      (.ret v (.opening (.arg (.var 0) (w::v::e) .done))) :=
  .step rfl (.step rfl (.step rfl (.refl _)))

def binderPadBody (a : Form) : Term :=
  rawTick (rawLet (.app (.spec (.var 1)) (.var 0)) (rawTick (.app (padRaw a) (.var 0))))

theorem binderPadEntry (op : ParameterFreeReaders.Op) (a : Form) (v w : Value) (e : List Value) :
    QuietPath op (openCall (.poly (.lam (binderPadBody a)) (v::e)) w)
      (.eval (binderPadBody a) (w::v::e) .done) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact .refl _

/-- This is the exact positive guarded opening computation, agnostic
between stored numerical folds and ordinary closed binders. Its
recursive premise is at the body and lifted link. -/
theorem guardedOpeningCore {m d : Nat} {op : ParameterFreeReaders.Op}
    {a A B : Form} {r s : Nat} {Q R : SlotBank} {l : Link} {dir : Bool}
    (stableQ : ∀ i,Stable (Q i)) (stableR : ∀ i,Stable (R i))
    (retPad : ∀ (T : Cell→Value→Prop),Stable T→∀ h y w e,
      Related m d op A (r+1) (extendSlots T Q) y w →
      Related m d op B (s+1) (extendSlots T R) (.guard h (.lift none l) dir y) (padValue a e w))
    (h : Nat) (x : Cell) (v : Value) (e : List Value)
    (hr : ∀ (T : Cell→Value→Prop),Stable T→∀ w,
      LocalSim m d op (Related m d op A (r+1) (extendSlots T Q)) (.run x [.opening]) (openCall v w)) :
    ∀ (T : Cell→Value→Prop),Stable T→∀ w,
      LocalSim m d op (Related m d op B (s+1) (extendSlots T R))
        (.run (.guard h l dir x) [.opening]) (openCall (.poly (.lam (binderPadBody a)) (v::e)) w) := by
  intro T hT w
  let ep := w::v::e
  let result := Term.app (.spec (.var 1)) (.var 0)
  let ret := rawTick (.app (padRaw a) (.var 0))
  have hc := binderPadEntry op a v w e
  apply LocalSim.quiet hc
  change LocalSim m d op _ _ (.eval (rawTick (rawLet result ret)) ep .done)
  apply localPay (relatedStable m d op B (s+1) (extendSlots T R) (stableExtend hT stableR))
  intro digit hd
  cases h with
  | zero => exact localBlocked
  | succ h =>
    have oldOpen : LocalSim m d op (Related m d op A (r+1) (extendSlots T Q))
        (.run x [.opening]) (.eval result ep .done) :=
      LocalSim.quiet (binderGuardArgument op v w e)
        ((hr T hT w).transport (openCallExtended v w (v::e))
          (relatedStable m d op A (r+1) (extendSlots T Q) (stableExtend hT stableQ)))
    have afterOpen : ∀ z u, Related m d op A (r+1) (extendSlots T Q) z u →
      LocalSim m d op (Related m d op B (s+1) (extendSlots T R))
        (.run z [.transport h (.lift none l) dir]) (.eval ret (u::ep) .done) := by
      intro z u hz
      exact localTransport (relatedStable m d op B (s+1) (extendSlots T R) (stableExtend hT stableR))
        z u h (.lift none l) dir a ep (retPad T hT h z u (u::ep) hz)
    change LocalSim m d op (Related m d op B (s+1) (extendSlots T R))
      (appendPhysical (.run x [.opening]) [.transport h (.lift none l) dir])
      (.eval (rawLet result ret) ep .done)
    exact localLet (by simp [localState,localOp]) oldOpen _ afterOpen

#print axioms guardedOpeningCore
end Aperture.Graded.Port.DirectReader
