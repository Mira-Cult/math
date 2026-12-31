import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRecode
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
private theorem cons0 {n:Nat} (a:Nat) (f:Fin n→Nat) : cons a f 0=a := rfl
private theorem consS {n:Nat} (a:Nat) (f:Fin n→Nat) (i:Fin n) : cons a f i.succ=f i := rfl

/-- Exact finite roster decoder; positive outputs encode a width and
payload, with 0 reserved for rejected tags. -/
def rosterDecoder : Nat→PR 1
  | 0=>inc (pair .zero (.proj 0))
  | n+1=>
    let i := one first (.proj 0 : PR 1)
    let v := one second (.proj 0 : PR 1)
    eqIf i .zero (one (rosterDecoder n) v)
      (eqIf i (constant 2) (inc (pair (constant (n+1)) v)) .zero)

theorem decoderExact (n : Nat) (i : Fin (n+1)) (p : Nat) :
    unary (rosterDecoder n) (blockCode n i p)=encode i.val p+1 := by
  induction n with
  | zero =>
    have e:i.val=0:=by omega
    rw [e]
    unfold unary rosterDecoder blockCode
    rw [runInc,runPair]
    rfl
  | succ n ih =>
    unfold blockCode
    by_cases h:i.val<n+1
    · rw [dite_eq_left h]
      unfold unary rosterDecoder
      simp only [runEq,runOne,runFirst,runSecond,runConstant,runPair,runInc,PR.eval,cons0,consS,decoded,ite_true]
      exact ih ⟨i.val,h⟩
    · rw [dite_eq_right h]
      unfold unary rosterDecoder
      simp only [runEq,runOne,runFirst,runSecond,runConstant,runPair,runInc,PR.eval,cons0,consS,decoded,Nat.reduceEqDiff,ite_false,ite_true]
      have e:i.val=n+1:=by omega
      rw [e]

def rosterEncoder : Nat→PR 2
  | 0=>.proj 1
  | n+1=>ltIf (.proj 0) (constant (n+1))
    (pair .zero (rosterEncoder n)) (pair (constant 2) (.proj 1))

theorem encoderExact (n : Nat) (i : Fin (n+1)) (p : Nat) :
    test (rosterEncoder n) i.val p=blockCode n i p := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold test rosterEncoder blockCode
    rw [runLt]
    simp only [runConstant,PR.eval,cons0,consS]
    by_cases h:i.val<n+1
    · rw [ite_eq_left h,dite_eq_left h,runPair]
      change encode 0 (test (rosterEncoder n) i.val p)=_
      rw [ih ⟨i.val,h⟩]
    · rw [ite_eq_right h,dite_eq_right h,runPair,runConstant]
      rfl

def recodePR (n m : Nat) : PR 1 :=
  let i:=one first (.proj 0 : PR 1)
  let p:=one second (.proj 0 : PR 1)
  let d:=one (rosterDecoder n) p
  let k:=one pred d
  eqIf i .zero (inc (.proj 0))
    (eqIf i (constant 2) (chooseZero d .zero (inc (pair (constant 2)
      (two (rosterEncoder m) (one first k) (one second k))))) .zero)

theorem recodePRNat (n m p : Nat) : unary (recodePR n m) (encode 0 p)=encode 0 p+1 := by
  unfold unary recodePR
  simp only [runEq,runOne,runFirst,PR.eval,cons0,consS,decoded,runInc,ite_true]

theorem recodePRBlock (n m : Nat) (h : n≤m) (i : Fin (n+1)) (p : Nat) :
    unary (recodePR n m) (encode 2 (blockCode n i p))=
      encode 2 (blockCode m ⟨i.val,by have :=i.isLt;omega⟩ p)+1 := by
  unfold unary recodePR
  simp only [runEq,runOne,runFirst,runSecond,runConstant,runChoose,runInc,runPair,runTwo,PR.eval,cons0,consS,decoded,
    decoderExact,runPred,Nat.add_sub_cancel,Nat.reduceEqDiff,ite_false,ite_true,Nat.succ_ne_zero,decoded]
  rw [encoderExact m ⟨i.val,by have :=i.isLt;omega⟩ p]

variable (K : Codes) (G : Grammar K)
theorem recodePRFixedExact (g n m : Nat) (h : n≤m) (x : JLabel K G g n) :
    unary (recodePR n m) (clockEncode K G g n x)=
      clockEncode K G g m (((fixedToFixed g n m h).component (A1 K G)).embed x)+1 := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b with
  | false=>exact recodePRNat n m _
  | true=>
    rcases x with ⟨i,x⟩
    exact recodePRBlock n m h i.down (payloadEncode K G g i.down.val x)

theorem recodePRMasterExact (n m : Nat) (h : n≤m) (x : MasterLabel K G n) :
    unary (recodePR n m) (masterEncode K G n x)=
      masterEncode K G m (((masterToMaster n m h).component (A1 K G)).embed x)+1 := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b with
  | false=>exact recodePRNat n m _
  | true=>
    rcases x with ⟨⟨i,j⟩,x⟩
    exact recodePRBlock n m h i.down (rowEncode K G i.down.val ⟨j,x⟩)

#print axioms recodePRFixedExact
#print axioms recodePRMasterExact
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

