import ParameterFreeReadersCoding.PositiveWitnessSubstitution
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates

/-- Structured finite arithmetic witness data for a fixed positive
type. Each field is a genuine first-order unary formula template.
A `next` witness is a family: its first *ambient* numeric parameter is
the new returned-value index. No recursive or infinite set-valued type
is introduced. A malformed shape has only the invalid-value case. -/
inductive WitnessData where
  | dummy
  | arr (arguments stack : Formula) (next : WitnessData)
  | poly (assignment stack : Formula) (next : WitnessData)
  deriving DecidableEq

def WitnessData.subst (W : WitnessData) (σ : Nat→NTerm) : WitnessData :=
  match W with
  | .dummy=>.dummy
  | .arr a k W=>.arr (paramSubst a σ) (paramSubst k σ) (W.subst (subLift σ))
  | .poly U k W=>.poly (paramSubst U σ) (paramSubst k σ) (W.subst (subLift σ))

def shiftNum : Nat→NTerm := fun n=>.var (n+1)
def WitnessData.shift (W : WitnessData) : WitnessData := W.subst shiftNum
def WitnessData.shiftFamily (W : WitnessData) : WitnessData := W.subst (subLift shiftNum)

def shiftTwicePred (C : Formula) : Formula := shiftPred (shiftPred C)

def structuredBad (s : RuntimeSymbols) (a : NamedTy) (names ρ : Nat→Formula) (v : NTerm) (w : WitnessData) : Formula :=
  match a with
  | .nat | .var _ | .named _ => (read (localPred s names ρ a) v).neg
  | .arr A C =>
      if localBool (.arr A C) then (read (localPred s names ρ (.arr A C)) v).neg
      else match w with
      | .arr arg stack W=>
        let names₂:=shiftAssignments names 2
        let ρ₂:=shiftAssignments ρ 2
        let wg := Formula.all (.disj (structuredBad s C (shiftAssignments names 3) (shiftAssignments ρ 3)
          (.var 0) W.shiftFamily.shiftFamily) (retOK s (.var 0) (.var 1)))
        .disj (.arith s.lambda [v] false)
          (.ex (.ex (.conj (read (shiftTwicePred arg) (.var 1))
            (.conj (read (shiftTwicePred stack) (.var 0))
              (.conj (read (localPred s names₂ ρ₂ A) (.var 1))
                (.conj wg (callOK s ((v.rename Nat.succ).rename Nat.succ) (.var 1) (.var 0)).neg))))))
      | _=>.arith s.lambda [v] false
  | .all C=>
      match w with
      | .poly U stack W=>
        let wg := Formula.all (.disj (structuredBad s C (shiftAssignments names 2)
          (extendAssignment (shiftTwicePred U) (shiftAssignments ρ 2)) (.var 0) W.shiftFamily)
          (retOK s (.var 0) (.var 1)))
        .disj (.arith s.poly [v] false)
          (.ex (.conj (read (shiftPred stack) (.var 0)) (.conj wg (openOK s (v.rename Nat.succ) (.var 0)).neg)))
      | _=>.arith s.poly [v] false
termination_by structural a

def structuredGood (s : RuntimeSymbols) (a : NamedTy) (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) : Formula :=
  .all (.disj (structuredBad s a (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0) W)
    (retOK s (.var 0) (k.rename Nat.succ)))

theorem structuredBadLocal (s : RuntimeSymbols) (a : NamedTy) (ha : a.localType)
    (names ρ : Nat→Formula) (v : NTerm) (w : WitnessData) :
    structuredBad s a names ρ v w=(read (localPred s names ρ a) v).neg := by
  cases a with
  | nat | var | named=>rfl
  | arr A C=>have h := (localBoolExact _).mpr ha; cases w <;> simp [structuredBad,h]
  | all C=>exact False.elim ha

/-- Local good hypotheses are entirely independent of the chosen
structured negative-witness family. -/
theorem structuredGoodLocal (s : RuntimeSymbols) (a : NamedTy) (ha : a.localType)
    (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    structuredGood s a names ρ k W=witnessedGood s a names ρ k (.arith s.numeral [] false) := by
  simp only [structuredGood,witnessedGood]
  rw [structuredBadLocal _ _ ha,badWitnessLocal _ _ ha]

#print axioms structuredBadLocal
#print axioms structuredGoodLocal
end ParameterFreeReaders.Buchholz.ID.Candidates
