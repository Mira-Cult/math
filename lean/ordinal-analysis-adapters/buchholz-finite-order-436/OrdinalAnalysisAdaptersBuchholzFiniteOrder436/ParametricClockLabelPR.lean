import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRecodePR
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRelabel
import ArithmeticCoding.ParametricWordMap
import ArithmeticCoding.ParametricCourse
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
private theorem cons0 {n:Nat} (a:Nat) (f:Fin n → Nat) : cons a f 0=a := rfl
private theorem consS {n:Nat} (a:Nat) (f:Fin n → Nat) (i:Fin n) : cons a f i.succ=f i := rfl

def paramHistoryPR (f : PR 2) : PR 2 :=
  paramWordMapPR (two (paramWordMapPR f) (.proj 1) (.proj 0))

theorem paramHistoryExact (f : PR 2) (p t : Nat) :
    test (paramHistoryPR f) t p=historyMapCode (test f p) t := by
  unfold paramHistoryPR historyMapCode
  rw [paramWordMapExact]
  apply congrArg pack
  apply List.map_congr_left
  intro a _
  unfold test
  rw [runTwo]
  change test (paramWordMapPR f) a p=_
  rw [paramWordMapExact]
  rfl

def paramPayloadPR (f : PR 2) : PR 2 :=
  chooseZero (one first (.proj 0)) (pair .zero (two (paramHistoryPR f) (one second (.proj 0)) (.proj 1))) (.proj 0)

theorem paramPayloadExact (f : PR 2) (p t : Nat) :
    test (paramPayloadPR f) t p=payloadMapCode (test f p) t := by
  unfold test paramPayloadPR payloadMapCode
  rw [runChoose,runPair,runTwo]
  simp only [runOne,runFirst,runSecond,PR.eval,cons0,consS]
  by_cases h:(decode t).1=0
  · rw [ite_eq_left h,ite_eq_left h]
    change encode 0 (test (paramHistoryPR f) (decode t).2 p)=_
    rw [paramHistoryExact]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]

/-- Map a recognized finite roster block payload, also changing its
outer roster bound from n to m. Invalid code fallback is not used on any
admitted input. -/
def paramRosterMapPR (n m : Nat) (P : PR 2) : PR 2 :=
  let d := one (rosterDecoder n) (.proj 0 : PR 2)
  let k := one pred d
  chooseZero d .zero (two (rosterEncoder m) (one first k) (two P (one second k) (.proj 1)))

theorem paramRosterMapExact (n m : Nat) (h : n≤m) (P : PR 2) (i : Fin (n+1)) (w p : Nat) :
    test (paramRosterMapPR n m P) (blockCode n i w) p=
      blockCode m ⟨i.val,by omega⟩ (test P w p) := by
  unfold test paramRosterMapPR
  simp only [runChoose,runOne,runTwo,runPred,runFirst,runSecond,PR.eval,cons0,consS,decoderExact,
    Nat.add_sub_cancel,decoded,Nat.succ_ne_zero,ite_false]
  rw [encoderExact m ⟨i.val,by omega⟩]
  rfl

def paramRowSelectPR (f : PR 2) : Nat → PR 3
  | 0=>two (paramRosterMapPR 0 0 (paramPayloadPR f)) (.proj 1) (.proj 2)
  | n+1=>eqIf (.proj 0) (constant (n+1))
    (two (paramRosterMapPR (n+1) (n+1) (paramPayloadPR f)) (.proj 1) (.proj 2))
    (paramRowSelectPR f n)

def eval3 (P : PR 3) (a b c : Nat) : Nat := P.eval (cons a (cons b (cons c Fin.elim0)))

theorem paramRowSelectExact (f : PR 2) (n d : Nat) (hd:d≤n) (g : Fin (d+1)) (w p : Nat) :
    eval3 (paramRowSelectPR f n) d (blockCode d g w) p=blockCode d g (payloadMapCode (test f p) w) := by
  induction n with
  | zero=>
    have e:d=0:=by omega
    subst d
    unfold eval3 paramRowSelectPR
    rw [runTwo]
    change test (paramRosterMapPR 0 0 (paramPayloadPR f)) (blockCode 0 g w) p=_
    rw [paramRosterMapExact 0 0 (by omega),paramPayloadExact]
  | succ n ih=>
    unfold eval3 paramRowSelectPR
    rw [runEq]
    simp only [runConstant,PR.eval,cons0,consS]
    by_cases e:d=n+1
    · subst d
      rw [ite_eq_left rfl,runTwo]
      change test (paramRosterMapPR (n+1) (n+1) (paramPayloadPR f)) (blockCode (n+1) g w) p=_
      rw [paramRosterMapExact (n+1) (n+1) (by omega),paramPayloadExact]
    · rw [ite_eq_right e]
      exact ih (by omega)

def paramMasterBlocksPR (n m : Nat) (f : PR 2) : PR 2 :=
  let d := one (rosterDecoder n) (.proj 0 : PR 2)
  let k := one pred d
  chooseZero d .zero (two (rosterEncoder m) (one first k)
    (three (paramRowSelectPR f n) (one first k) (one second k) (.proj 1)))

theorem paramMasterBlocksExact (f : PR 2) (n m : Nat) (h:n≤m) (d : Fin (n+1)) (g : Fin (d.val+1)) (w p : Nat) :
    test (paramMasterBlocksPR n m f) (blockCode n d (blockCode d.val g w)) p=
      blockCode m ⟨d.val,by omega⟩ (blockCode d.val g (payloadMapCode (test f p) w)) := by
  unfold test paramMasterBlocksPR
  rw [runChoose,runTwo,runThree]
  simp only [runOne,runPred,runFirst,runSecond,PR.eval,cons0,consS,decoderExact,Nat.add_sub_cancel,
    decoded,Nat.succ_ne_zero,ite_false]
  change test (rosterEncoder m) d.val (eval3 (paramRowSelectPR f n) d.val (blockCode d.val g w) p)=_
  rw [paramRowSelectExact f n d.val (by omega),encoderExact m ⟨d.val,by omega⟩]
  rfl

#print axioms paramPayloadExact
#print axioms paramRosterMapExact
#print axioms paramMasterBlocksExact
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

