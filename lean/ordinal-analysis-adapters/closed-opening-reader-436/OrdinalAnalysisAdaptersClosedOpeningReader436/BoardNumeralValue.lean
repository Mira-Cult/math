import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardNumeralLoop
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def numSecondRaw : Term := .lam (rawTick (.app (padRaw StepForm) (.lam iterBodyRaw)))
def numOpenRaw : Term := .lam (rawTick (.app (padRaw NumBodyForm) numSecondRaw))
def numMakerRaw : Term := .lam (.gen numOpenRaw)

theorem numeralMakerExact : numeralMaker.term=numMakerRaw := by
  simp [numeralMaker,numMakerRaw,numOpenRaw,numSecondRaw,iterBodyRaw,iterLetRaw,
    iterStepRaw,iterCallRaw,Checked.lam,Checked.tick,Checked.app,Checked.appendEnv,
    Checked.top,Checked.var,Checked.letIn,Checked.weaken,Checked.draw,Checked.gen,Checked.recur,
    padRawExact,rawTick,rawLet]

theorem relatedIter (m d : Nat) (op : ParameterFreeReaders.Op) (r : Nat) (Q : SlotBank)
    (stable : ∀ i,Stable (Q i)) (g : Cell) (f default : Value) (n : Nat) (e : List Value)
    (hg : Related m d op StepForm r Q g f) :
    Related m d op StepForm r Q (.iter n g) (.lam iterBodyRaw (f::default::.num n::e)) := by
  intro x a hx
  apply LocalSim.quiet (.step rfl (.refl _) : QuietPath op
      (.call (.lam iterBodyRaw (f::default::.num n::e)) a .done)
      (.eval iterBodyRaw (a::f::default::.num n::e) .done))
  change LocalSim m d op _ _ (.eval (rawTick iterLetRaw) (a::f::default::.num n::e) .done)
  apply localPay (relatedStable m d op (.slot 0) r Q stable)
  intro digit hd
  change LocalSim m d op _ (.run x [.loop n g]) (.eval iterLetRaw (a::f::default::.num n::e) .done)
  exact LocalSim.quiet (iterLoopStart op a f default n e)
    (relatedLoop m d op r Q stable g f a (default::.num n::e) hg 0 n x a hx)

theorem relatedNumSecond (m d : Nat) (op : ParameterFreeReaders.Op) (r : Nat) (Q : SlotBank)
    (stable : ∀ i,Stable (Q i)) (default : Value) (n : Nat) (e : List Value) :
    Related m d op NumBodyForm r Q (.num n false) (.lam (bodyRaw numSecondRaw) (default::.num n::e)) := by
  intro g f hg
  apply LocalSim.quiet (.step rfl (.refl _) : QuietPath op
    (.call (.lam (bodyRaw numSecondRaw) (default::.num n::e)) f .done)
    (.eval (rawTick (.app (padRaw StepForm) (.lam iterBodyRaw))) (f::default::.num n::e) .done))
  apply localPay (relatedStable m d op StepForm r Q stable)
  intro digit hd
  change LocalSim m d op (Related m d op StepForm r Q) (.run (wrap d (.iter n g)) [])
    (.eval (.app (padRaw StepForm) (.lam iterBodyRaw)) (f::default::.num n::e) .done)
  exact localPadLambda StepForm iterBodyRaw (f::default::.num n::e)
    (relatedWrap (z:=1) (by decide) stable (relatedIter m d op r Q stable g f default n e hg) _)

theorem numeralOpenStart (op : ParameterFreeReaders.Op) (n : Nat) (e : List Value) (v : Value) :
    QuietPath op (openCall (.poly numOpenRaw (.num n::e)) v)
      (.eval (rawTick (.app (padRaw NumBodyForm) numSecondRaw)) (v::.num n::e) .done) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact .refl _

/-- The actual finite polymorphic numeral constructor realizes every
physical first numeral. Its opened type acts on an arbitrary stable
payload relation and uses literal numerical recursion. -/
theorem relatedNumeral (m d : Nat) (op : ParameterFreeReaders.Op) (r : Nat) (Q : SlotBank)
    (stable : ∀ i,Stable (Q i)) (n : Nat) (e : List Value) :
    Related m d op Form.numeral r Q (.num n true) (.poly numOpenRaw (.num n::e)) := by
  intro T hT v
  apply LocalSim.quiet (numeralOpenStart op n e v)
  apply localPay (relatedStable m d op NumBodyForm (r+1) (extendSlots T Q) (stableExtend hT stable))
  intro digit hd
  change LocalSim m d op (Related m d op NumBodyForm (r+1) (extendSlots T Q))
    (.run (wrap d (.num n false)) []) (.eval (.app (padRaw NumBodyForm) numSecondRaw) (v::.num n::e) .done)
  change LocalSim m d op (Related m d op NumBodyForm (r+1) (extendSlots T Q))
    (.run (wrap d (.num n false)) []) (.eval (.app (padRaw NumBodyForm) (.lam (bodyRaw numSecondRaw))) (v::.num n::e) .done)
  exact localPadLambda NumBodyForm (bodyRaw numSecondRaw) (v::.num n::e)
    (relatedWrap (z:=1) (by decide) (stableExtend hT stable)
      (relatedNumSecond m d op (r+1) (extendSlots T Q) (stableExtend hT stable) v n e) _)

#print axioms numeralMakerExact
#print axioms relatedNumeral
end Aperture.Graded.Port.DirectReader
