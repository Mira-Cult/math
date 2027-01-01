import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardStackPayment
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def iterCallRaw : Term := .app (.app (padRaw StepForm) (.var 3)) (.var 0)
def iterStepRaw : Term := .lam (.lam (rawTick iterCallRaw))
def iterLetRaw : Term := rawLet (.recur (.var 3) (.var 0) iterStepRaw) (rawTick (.var 0))
def iterBodyRaw : Term := rawTick iterLetRaw

def iterStepVal (e : List Value) : Value := .lam (.lam (rawTick iterCallRaw)) e
def iterFinish (e : List Value) : Stack := .fn (.lam (rawTick (.var 0)) e) .done

theorem iterCallStart (op : ParameterFreeReaders.Op) (a f base : Value) (i : Nat) (e : List Value) :
    QuietPath op (.eval iterCallRaw (a::.num i::base::f::e) .done)
      (.call (padValue StepForm (a::.num i::base::f::e) f) a .done) := by
  have h := padFunctionStart op StepForm (.var 0) (a::.num i::base::f::e) 3 f rfl
  exact h.trans (.step rfl (.step rfl (.refl _)))

theorem iterLoopStart (op : ParameterFreeReaders.Op) (a f default : Value) (n : Nat) (e : List Value) :
    QuietPath op (.eval iterLetRaw (a::f::default::.num n::e) .done)
      (.loop 0 n a (iterStepVal (a::f::default::.num n::e)) (iterFinish (a::f::default::.num n::e))) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact .refl _

theorem iterLoopZeroStart (op : ParameterFreeReaders.Op) (a f base : Value) (i : Nat) (e : List Value) :
    QuietPath op (.loop i 0 a (iterStepVal (base::f::e)) (iterFinish (base::f::e)))
      (.eval (rawTick (.var 0)) (a::base::f::e) .done) :=
  .step rfl (.step rfl (.step rfl (.refl _)))

theorem iterLoopSuccStart (op : ParameterFreeReaders.Op) (a f base : Value) (i n : Nat) (e : List Value) :
    QuietPath op (.loop i (n+1) a (iterStepVal (base::f::e)) (iterFinish (base::f::e)))
      (.eval (rawTick iterCallRaw) (a::.num i::base::f::e)
        (.recNext i n (iterStepVal (base::f::e)) (iterFinish (base::f::e)))) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact .refl _

/-- Literal numeric Loop at the supplied abstract slot relation.
Each nonzero iteration pays the raw Loop step, invokes the actual
wrapped callback, and resumes at the returned accumulator; zero pays
its own final physical instruction. No query-rank estimate is assumed. -/
theorem relatedLoop (m d : Nat) (op : ParameterFreeReaders.Op) (r : Nat) (Q : SlotBank)
    (stable : ∀ i,Stable (Q i)) (g : Cell) (f base : Value) (e : List Value)
    (hg : Related m d op StepForm r Q g f) (i n : Nat) (x : Cell) (a : Value)
    (hx : Related m d op (.slot 0) r Q x a) :
    LocalSim m d op (Related m d op (.slot 0) r Q) (.run x [.loop n g])
      (.loop i n a (iterStepVal (base::f::e)) (iterFinish (base::f::e))) := by
  induction n generalizing i x a with
  | zero =>
    apply LocalSim.quiet (iterLoopZeroStart op a f base i e)
    apply localPay (relatedStable m d op (.slot 0) r Q stable)
    intro digit hd
    change LocalSim m d op (Related m d op (.slot 0) r Q) (.run x [])
      (.eval (.var 0) (a::base::f::e) .done)
    exact LocalSim.quiet (.step rfl (.refl _)) (localReturn hx)
  | succ n ih =>
    apply LocalSim.quiet (iterLoopSuccStart op a f base i n e)
    apply tickStackPay (relatedStable m d op (.slot 0) r Q stable)
    intro digit hd
    let ep := a::.num i::base::f::e
    have hf := relatedWrap (A:=StepForm) (z:=1) (by decide) stable hg ep
    have hcall : LocalSim m d op (Related m d op (.slot 0) r Q)
        (.run x [.call (wrap d g)]) (.eval iterCallRaw ep .done) :=
      LocalSim.quiet (iterCallStart op a f base i e) (hf x a hx)
    have htail (y : Cell) (w : Value) (hy : Related m d op (.slot 0) r Q y w) :
        LocalSim m d op (Related m d op (.slot 0) r Q) (.run y [.loop n g])
          (.ret w (.recNext i n (iterStepVal (base::f::e)) (iterFinish (base::f::e)))) :=
      LocalSim.quiet (.step rfl (.refl _)) (ih (i+1) y w hy)
    change LocalSim m d op (Related m d op (.slot 0) r Q)
      (appendPhysical (.run x [.call (wrap d g)]) [.loop n g])
      (appendConfig (.eval iterCallRaw ep .done) (.recNext i n (iterStepVal (base::f::e)) (iterFinish (base::f::e))))
    exact localCompose (by simp [localState,localOp]) hcall _ _ htail

#print axioms relatedLoop
end Aperture.Graded.Port.DirectReader
