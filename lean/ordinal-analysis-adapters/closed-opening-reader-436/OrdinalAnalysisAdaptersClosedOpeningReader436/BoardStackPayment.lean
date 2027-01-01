import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardWireTheorem
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem StackMatch.refl (k : Stack) : StackMatch k k := by
  induction k with
  | done => exact .done
  | arg t e k ih => simpa only [Term.rename_id] using StackMatch.arg id (t:=t) (EnvMatch.refl e) ih
  | fn v k ih => exact .fn (.same v) ih
  | opening k ih => exact .opening ih
  | recN z f e k ih => simpa only [Term.rename_id] using StackMatch.recN id (z:=z) (f:=f) (EnvMatch.refl e) ih
  | recZ n f e k ih => simpa only [Term.rename_id] using StackMatch.recZ id (f:=f) (n:=n) (EnvMatch.refl e) ih
  | recS n z k ih => exact .recS (.same z) ih
  | recAt i n z f k ih => exact .recAt (.same z) (.same f) ih
  | recNext i n f k ih => exact .recNext (.same f) ih
  | primL c u e k ih => simpa only [Term.rename_id] using StackMatch.primL id (t:=u) (c:=c) (EnvMatch.refl e) ih
  | primR c a k ih => exact .primR ih

theorem tickStackAcc (op : ParameterFreeReaders.Op) (t : Term) (e : List Value) (k : Stack)
    (h : Acc (Step op) (.eval (rawTick t) e k)) (n : Nat) :
    Acc (Step op) (.eval t.weaken (.num n::e) k) :=
 (((((h.inv .app).inv .lam).inv .argument).inv (.draw (n:=n))).inv .function).inv .beta

theorem tickStackTree (op : ParameterFreeReaders.Op) (t : Term) (e : List Value) (k : Stack)
    (h : Acc (Step op) (.eval (rawTick t) e k)) :
    readerTree op (.eval (rawTick t) e k) h=
      .node (fun n=>readerTree op (.eval t.weaken (.num n::e) k) (tickStackAcc op t e k h n)) := by
  rw [readerTreeNext _ (d:=.eval (.lam t.weaken) e (.arg .draw e k)) rfl,
    readerTreeNext _ (d:=.ret (.lam t.weaken e) (.arg .draw e k)) rfl,
    readerTreeNext _ (d:=.eval .draw e (.fn (.lam t.weaken e) k)) rfl,
    readerTreeDraw]
  apply congrArg ReturnTree.node
  funext n
  change readerTree op (.ret (.num n) (.fn (.lam t.weaken e) k)) _=_
  rw [readerTreeNext _ (d:=.call (.lam t.weaken e) (.num n) k) rfl]
  exact readerTreeNext _ rfl

theorem tickStackPay {m d : Nat} {op : ParameterFreeReaders.Op} {R : Cell→Value→Prop}
    (stable : Stable R) (x : Cell) (u : List Frame) (o : Frame) (t : Term) (e : List Value) (k : Stack)
    (h : ∀ a,legalDigit a o=true→LocalSim m d op R (step (board m d) x u a o) (.eval t e k)) :
    LocalSim m d op R (.run x (o::u)) (.eval (rawTick t) e k) := by
  intro hp hc
  rw [physicalTreeNext,tickStackTree]
  apply Sim.pay id
  intro n
  by_cases hn : legalDigit n o=true
  · change Sim R (if legalDigit n o then _ else .leaf none) (readerTree op (.eval t.weaken (.num n::e) k) _)
    rw [ite_eq_left hn]
    have hmatch : ConfigMatch (.eval t e k) (.eval t.weaken (.num n::e) k) :=
      .eval Nat.succ (EnvMatch.weaken _ _) (StackMatch.refl _)
    exact (h n hn).transport hmatch stable (hp.inv (.move x u o n)) (tickStackAcc op t e k hc n)
  · change Sim R (if legalDigit n o then _ else .leaf none) (readerTree op (.eval t.weaken (.num n::e) k) _)
    rw [ite_eq_right hn]
    trivial

#print axioms tickStackPay
end Aperture.Graded.Port.DirectReader
