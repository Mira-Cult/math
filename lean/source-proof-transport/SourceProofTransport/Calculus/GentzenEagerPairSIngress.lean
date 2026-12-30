import GradedClocks.Internal.ApertureTierPair
import GradedClocks.Internal.ApertureRaw
import GradedClocks.Internal.ApertureWidth
import GradedClocks.Internal.ApertureSyntax
import GradedClocks.Internal.ApertureSpecialize
import GradedClocks.Internal.ApertureRank
import GradedClocks.Internal.ApertureFork
import GradedClocks.Internal.ApertureCPS
import GradedClocks.Internal.ApertureSimulation
import GradedClocks.Internal.ApertureCpsScope
import GradedClocks.Internal.ApertureTyping
import GradedClocks.Internal.ApertureContinuation
import GradedClocks.Internal.ApertureTypedSeed
import GradedClocks.Internal.ApertureReader
import GradedClocks.Internal.ApertureOnline
import GradedClocks.Internal.ApertureReadTerm
import GradedClocks.Internal.ApertureOnlineSeed
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureChurch
import GradedClocks.Internal.ApertureOracle
import GradedClocks.Internal.ApertureDialogue
import GradedClocks.Internal.ApertureOracleIter
import GradedClocks.Internal.ApertureOracleSim

namespace Aperture.Pure.Oracle.EagerPairIngress
open Aperture.Pure
open Aperture.Pure.Online (Obs)

inductive QuietStep : Config → Config → Prop where
  | app {m a ρ k} :
      QuietStep (.eval (.app m a) ρ k) (.eval m ρ (.arg a ρ k))
  | var {i ρ k} :
      QuietStep (.eval (.var i) ρ k) (.ret (ρ i) k)
  | lam {b ρ k} :
      QuietStep (.eval (.lam b) ρ k) (.ret (.clos b ρ) k)
  | arg {v b ρ k} :
      QuietStep (.ret v (.arg b ρ k)) (.eval b ρ (.fn v k))
  | fn {f a k} :
      QuietStep (.ret a (.fn f k)) (.call f a k)
  | beta {b ρ v k} :
      QuietStep (.call (.clos b ρ) v k) (.eval b (extend v ρ) k)

theorem QuietStep.prepend {a b : Config} (s : QuietStep a b) {t : Obs} :
    Runs b t → Runs a t := by cases s <;> intro h <;> constructor <;> exact h

inductive Span : Config → Nat → Config → Prop where
  | nil {s} : Span s 0 s
  | cons {a b c n} : QuietStep a b → Span b n c → Span a (n+1) c

theorem Span.prepend {a b : Config} {n : Nat} (s : Span a n b) {t : Obs} :
    Runs b t → Runs a t := by
  induction s with
  | nil => exact id
  | cons q _ ih => exact fun h => q.prepend (ih h)

theorem Span.append {a b c : Config} {m n : Nat} (x : Span a m b)
    (y : Span b n c) : Span a (m+n) c := by
  induction x with
  | nil => simpa using y
  | @cons a d b m s _ ih => simpa only [Nat.succ_add] using Span.cons s (ih y)

structure Inlet where
  m : E
  splitCap : Locals
  u : Value
  v : Value
  pairTail : Locals
  caller : Locals
  cacheSlot : Nat
  acceptSlot : Nat
  saved : Stack

namespace Inlet

def split (x : Inlet) : Value := .clos (compile (.lam x.m)) x.splitCap
def splitPartial (x : Inlet) : Value := .clos (compile x.m) (extend x.u x.splitCap)
def ell (x : Inlet) : Locals := extend x.split (extend x.v (extend x.u x.pairTail))
def cache (x : Inlet) : Value := x.caller x.cacheSlot
def accept (x : Inlet) : Value := x.caller x.acceptSlot
def stack (x : Inlet) : Stack :=
  .arg (.var x.cacheSlot) x.caller (.arg (.var x.acceptSlot) x.caller x.saved)

def tailK : S := .app (.app (.var 0) (.var 2)) (.var 1)
def closureP (x : Inlet) : Value :=
  .clos (.lam tailK) (extend x.splitPartial (extend x.u x.splitCap))
def secondCall : S := .app (.var 0) (.var 2)
def closureF (x : Inlet) : Value := .clos secondCall x.ell
def relayBody : S := .app (.app (.app (.var 4) (.var 1)) (.var 0)) (.var 2)
def relayed (x : Inlet) : Value := .clos (.lam relayBody)
  (extend x.accept (extend x.cache (extend x.closureF (extend x.closureP x.ell))))
def afterPure (x : Inlet) : Locals :=
  extend x.relayed (extend x.cache (extend x.splitPartial (extend x.u x.splitCap)))
def returnEnv (x : Inlet) : Locals := extend x.cache (extend x.splitPartial
  (extend x.accept (extend x.cache (extend x.closureF (extend x.closureP x.ell)))))
def returnStack (x : Inlet) : Stack := .arg (.var 0) x.returnEnv
  (.arg (.var 2) x.returnEnv x.saved)

def churchPair (x : Inlet) : Value := .clos
  (compile (Aperture.Tier.Source.AndIntro.pairBody 1 0))
  (extend x.v (extend x.u x.pairTail))
def actualCall (x : Inlet) : Config := .call x.churchPair x.split x.stack

def start (x : Inlet) : Config := .eval (compile (Aperture.Tier.Source.AndIntro.pairBody 1 0)) x.ell x.stack
def firstTail (x : Inlet) : Stack :=
  .fn (.clos (.lam (.lam (.lam
    (.app (.app (.var 3) (.var 1)) (.lam (.lam relayBody)))))) x.ell)
    (.arg (.lam secondCall) x.ell x.stack)
def pendingFirst (x : Inlet) : Config := .call x.split x.u x.firstTail
def packedPartial (x : Inlet) : Config := .ret x.closureP x.firstTail
def pendingRelay (x : Inlet) : Config :=
  .call x.relayed x.splitPartial (.arg (.var 1) x.afterPure x.saved)
def enteredRelay (x : Inlet) : Config := .eval relayBody x.returnEnv x.saved
def pendingBodyAdapter (x : Inlet) : Config := .call x.closureF x.splitPartial x.returnStack
def pendingSecond (x : Inlet) : Config := .call x.splitPartial x.v x.returnStack
def enteredM (x : Inlet) : Config :=
  .eval (compile x.m) (extend x.v (extend x.u x.splitCap)) x.returnStack

theorem toFirst (x : Inlet) : Span x.start 9 x.pendingFirst :=
    .cons .app <|
      .cons .app <|
        .cons .lam <|
          .cons .arg <|
            .cons .app <|
              .cons .var <|
                .cons .arg <|
                  .cons .var <|
                    .cons .fn <|
    .nil

theorem makePartial (x : Inlet) : Span x.pendingFirst 8 x.packedPartial :=
    .cons .beta <|
      .cons .app <|
        .cons .lam <|
          .cons .arg <|
            .cons .lam <|
              .cons .fn <|
                .cons .beta <|
                  .cons .lam <|
    .nil

set_option maxHeartbeats 1200000 in
theorem toRelay (x : Inlet) : Span x.packedPartial 35 x.pendingRelay :=
    .cons .fn <|
      .cons .beta <|
        .cons .lam <|
          .cons .arg <|
            .cons .lam <|
              .cons .fn <|
                .cons .beta <|
                  .cons .lam <|
                    .cons .arg <|
                    .cons .var <|
                    .cons .fn <|
                    .cons .beta <|
                    .cons .lam <|
                    .cons .arg <|
                    .cons .var <|
                    .cons .fn <|
                    .cons .beta <|
                    .cons .app <|
                    .cons .app <|
                    .cons .var <|
                    .cons .arg <|
                    .cons .var <|
                    .cons .fn <|
                    .cons .beta <|
                    .cons .lam <|
                    .cons .arg <|
                    .cons .lam <|
                    .cons .fn <|
                    .cons .beta <|
                    .cons .app <|
                    .cons .app <|
                    .cons .var <|
                    .cons .arg <|
                    .cons .var <|
                    .cons .fn <|
    .nil

theorem enterRelay (x : Inlet) : Span x.pendingRelay 6 x.enteredRelay :=
    .cons .beta <|
      .cons .lam <|
        .cons .arg <|
          .cons .var <|
            .cons .fn <|
              .cons .beta <|
    .nil

theorem toBodyAdapter (x : Inlet) : Span x.enteredRelay 7 x.pendingBodyAdapter :=
    .cons .app <|
      .cons .app <|
        .cons .app <|
          .cons .var <|
            .cons .arg <|
              .cons .var <|
                .cons .fn <|
    .nil

theorem toSecond (x : Inlet) : Span x.pendingBodyAdapter 6 x.pendingSecond :=
    .cons .beta <|
      .cons .app <|
        .cons .var <|
          .cons .arg <|
            .cons .var <|
              .cons .fn <|
    .nil

theorem intoM (x : Inlet) : Span x.pendingSecond 1 x.enteredM :=
    .cons .beta .nil

theorem full (x : Inlet) : Span x.start 72 x.enteredM :=
  x.toFirst.append (x.makePartial.append (x.toRelay.append (x.enterRelay.append
    (x.toBodyAdapter.append (x.toSecond.append x.intoM)))))

theorem actualPairEntry (x : Inlet) : Span x.actualCall 1 x.start := .cons .beta .nil

theorem fromActualCall (x : Inlet) : Span x.actualCall 73 x.enteredM :=
  x.actualPairEntry.append x.full

theorem underRoot (x : Inlet) {r : Config} {n : Nat} (root : Span r n x.actualCall) :
    Span r (n+73) x.enteredM :=
  root.append x.fromActualCall

theorem originalReaderOperands (x : Inlet) :
    x.returnEnv 0 = x.cache ∧ x.returnEnv 1 = x.splitPartial ∧ x.returnEnv 2 = x.accept ∧
    x.returnEnv 4 = x.closureF ∧ (extend x.splitPartial x.ell) 2 = x.v :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

structure RelatedInlet (x : Inlet) (st : Aperture.Pure.Online.State) (op : Handler) (ρS ρP : Env)
    (u v : Data) (p : List Nat) : Prop where
  splitScope : ∀ i, Rel st op (ρS i) (x.splitCap i)
  pairScope : ∀ i, Rel st op (ρP i) (x.pairTail i)
  chosenLeft : Rel st op u x.u
  chosenRight : Rel st op v x.v
  currentCache : st p x.cache

theorem RelatedInlet.splitExact {x st op ρS ρP u v p} (a : RelatedInlet x st op ρS ρP u v p) :
    Rel st op (.clos (.lam x.m) ρS) x.split :=
  .clos a.splitScope

theorem RelatedInlet.pairExact {x st op ρS ρP u v p} (a : RelatedInlet x st op ρS ρP u v p) :
    Rel st op (.clos (Aperture.Tier.Source.AndIntro.pairBody 1 0) (extend v (extend u ρP)))
      x.churchPair :=
  .clos (extended (extended a.pairScope a.chosenLeft) a.chosenRight)

theorem RelatedInlet.partialExact {x st op ρS ρP u v p} (a : RelatedInlet x st op ρS ρP u v p) :
    Rel st op (.clos x.m (extend u ρS)) x.splitPartial :=
  .clos (extended a.splitScope a.chosenLeft)

theorem RelatedInlet.enteredExact {x st op ρS ρP u v p} (a : RelatedInlet x st op ρS ρP u v p) :
    ∀ i, Rel st op (extend v (extend u ρS) i) (extend x.v (extend x.u x.splitCap) i) :=
  extended (extended a.splitScope a.chosenLeft) a.chosenRight

end Inlet

#print axioms Inlet.full
#print axioms Inlet.fromActualCall
#print axioms Inlet.RelatedInlet.pairExact
#print axioms Span.prepend
#print axioms Inlet.originalReaderOperands
#print axioms Inlet.RelatedInlet.partialExact
#print axioms Inlet.RelatedInlet.enteredExact
end Aperture.Pure.Oracle.EagerPairIngress
