import OrdinalAnalysisAdaptersAggregate436.AddressCodes
import ArithmeticCoding.IndexedCourse
import ArithmeticCoding.Numeric
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded)

def expWordStep : PR 2 :=
  let n : PR 2 := .proj 0
  let payload := one second (one pred n)
  let tag := one first (one pred n)
  let head := one first payload
  let tail := one second payload
  let q := lookupPrev (.proj 1) n tail
  chooseZero n .zero
    (eqIf tag (constant 3) (chooseZero payload (constant 1) .zero)
      (eqIf tag (constant 4) (chooseZero q .zero (inc (inc (pair head (one pred q))))) .zero))

def expWordPR : PR 1 := coursePR expWordStep

theorem expWordStepResult (n state : Nat) :
    test expWordStep n state =
      if n=0 then 0 else
        let p := decode (n-1)
        if p.1=3 then if p.2=0 then 1 else 0
        else if p.1=4 then
          let q := decode p.2
          let r := ((unpack state)[n-1-q.2]?).getD 0
          if r=0 then 0 else encode q.1 (r-1)+1+1
        else 0 := by
  unfold test expWordStep
  simp only [runChoose,runEq,runConstant,runInc,runPair,runOne,runFirst,runSecond,runPred,
    PR.eval,cons,lookupPrevExact]
  rfl

theorem expWordTableExact (xs : List Address) :
    test expWordStep (Address.exponent xs).code (pack (valueTable expWordStep (Address.exponent xs).code)) =
      pack (xs.map Address.code)+1 := by
  induction xs with
  | nil => simp [expWordStepResult,Address.exponent,Address.code,decoded,pack]
  | cons a xs ih =>
    let t := (Address.exponent xs).code
    let n := (Address.exponent (a::xs)).code
    have hlt : t<n := by
      have h := encodeGeRight a.code t
      have h' := encodeGeRight 4 (encode a.code t)
      change t<encode 4 (encode a.code t)+1
      omega
    rw [expWordStepResult]
    change (if n=0 then 0 else _) = _
    have hn : n≠0 := by omega
    rw [ite_eq_right hn]
    have q : decode (n-1)=(4,encode a.code t) := by
      simp [n,t,Address.exponent,Address.code,decoded]
    rw [q]
    simp only [show (4:Nat)≠3 by decide,ite_false,ite_true,decoded,unpack_pack]
    rw [valueTableLookup _ _ _ hlt]
    change (if (test expWordStep t (pack (valueTable expWordStep t)))=0 then 0 else _) = _
    rw [ih]
    simp [pack]

theorem expWordPRExact (xs : List Address) :
    unary expWordPR (Address.exponent xs).code = pack (xs.map Address.code)+1 := by
  rw [expWordPR,coursePRExact]
  exact expWordTableExact xs

#print axioms expWordPRExact
end NativeLongAsk.OrderSemantic