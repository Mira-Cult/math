import OrdinalAnalysisAdaptersAggregate436.AddressComparePR
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded encoded)

theorem Address.parseStable (fuel n : Nat) (h : n<fuel) :
    Address.parse fuel n=Address.decode n := by
  cases e : Address.decode n with
  | none =>
    cases p : Address.parse fuel n with
    | none => rfl
    | some a =>
      have ha := Address.parseSound p
      rw [←ha,Address.decodeCode] at e
      contradiction
  | some a =>
    have ha := Address.decodeSound e
    rw [←ha]
    exact Address.parseCode a _ (ha.symm ▸ h)

def canonicalBit (n : Nat) : Nat := if (Address.decode n).isSome then 1 else 0

def syntaxValidStep : PR 2 :=
  let n : PR 2 := .proj 0
  let tag := addrTag n
  let payload := addrPayload n
  let head := one first payload
  let tail := one second payload
  let lookup := fun key=>lookupPrev (.proj 1) n key
  let unaryStep := lookup payload
  let binaryStep := chooseZero (lookup head) .zero (lookup tail)
  chooseZero n (constant 1)
    (eqIf tag (constant 0) unaryStep
      (eqIf tag (constant 1) unaryStep
        (eqIf tag (constant 2) binaryStep
          (eqIf tag (constant 3) (chooseZero payload (constant 1) .zero)
            (eqIf tag (constant 4) binaryStep
              (eqIf tag (constant 5) (lookup tail) .zero))))))

def addressSyntaxValidPR : PR 1 := coursePR syntaxValidStep

def syntaxResult (prev : Nat→Nat) (n : Nat) : Nat :=
  if n=0 then 1 else
    let p := decode (n-1)
    let q := decode p.2
    if p.1=0 then prev p.2 else if p.1=1 then prev p.2
    else if p.1=2 then if prev q.1=0 then 0 else prev q.2
    else if p.1=3 then if p.2=0 then 1 else 0
    else if p.1=4 then if prev q.1=0 then 0 else prev q.2
    else if p.1=5 then prev q.2 else 0

theorem syntaxValidStepExact (n state : Nat) :
    test syntaxValidStep n state =
      syntaxResult (fun k=>((unpack state)[n-1-k]?).getD 0) n := by
  unfold test syntaxValidStep syntaxResult addrTag addrPayload
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,runPred,PR.eval,cons,lookupPrevExact]
  rfl

theorem syntaxResultCorrect (prev : Nat→Nat) (n : Nat)
    (h : ∀ k<n, prev k=canonicalBit k) :
    syntaxResult prev n=canonicalBit n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases hp : decode n with
    | mk tag pay =>
      have he : encode tag pay=n := by simpa [hp] using encoded n
      have hpay : pay<n+1 := by have q := encodeGeRight tag pay; omega
      have h₀ : (decode pay).1<n+1 := by
        have q := encodeGeLeft (decode pay).1 (decode pay).2
        rw [encoded] at q
        omega
      have h₁ : (decode pay).2<n+1 := by
        have q := encodeGeRight (decode pay).1 (decode pay).2
        rw [encoded] at q
        omega
      unfold canonicalBit
      change _ = if (match (decode n).1 with
        | 0 => (Address.parse (n+1) (decode n).2).map Address.left
        | 1 => (Address.parse (n+1) (decode n).2).map Address.right
        | 2 =>
          match Address.parse (n+1) (decode (decode n).2).1,Address.parse (n+1) (decode (decode n).2).2 with
          | some a,some b => some (Address.product a b)
          | _,_ => none
        | 3 => if (decode n).2=0 then some Address.expNil else none
        | 4 =>
          match Address.parse (n+1) (decode (decode n).2).1,Address.parse (n+1) (decode (decode n).2).2 with
          | some a,some b => some (Address.expCons a b)
          | _,_ => none
        | 5 => (Address.parse (n+1) (decode (decode n).2).2).map (Address.indexed (decode (decode n).2).1)
        | _ => none).isSome then 1 else 0
      rw [hp]
      simp [syntaxResult,hp]
      rcases tag with (_|tag)
      · simp [h pay hpay,canonicalBit,Address.parseStable _ _ hpay]
      · rcases tag with (_|tag)
        · simp [h pay hpay,canonicalBit,Address.parseStable _ _ hpay]
        · rcases tag with (_|tag)
          · rw [h _ h₀,h _ h₁]
            simp [canonicalBit,Address.parseStable _ _ h₀,Address.parseStable _ _ h₁]
            cases Address.decode (decode pay).1 <;> cases Address.decode (decode pay).2 <;> rfl
          · rcases tag with (_|tag)
            · by_cases hp : pay=0 <;> simp [hp]
            · rcases tag with (_|tag)
              · rw [h _ h₀,h _ h₁]
                simp [canonicalBit,Address.parseStable _ _ h₀,Address.parseStable _ _ h₁]
                cases Address.decode (decode pay).1 <;> cases Address.decode (decode pay).2 <;> rfl
              · rcases tag with (_|tag)
                · simp [h _ h₁,canonicalBit,Address.parseStable _ _ h₁]
                · rfl

theorem syntaxCourseExact (n : Nat) :
    test syntaxValidStep n (pack (valueTable syntaxValidStep n))=canonicalBit n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [syntaxValidStepExact]
    apply syntaxResultCorrect
    intro k hk
    rw [unpack_pack,valueTableLookup _ _ _ hk]
    exact ih k hk

theorem addressSyntaxValidExact (n : Nat) : unary addressSyntaxValidPR n=canonicalBit n := by
  rw [addressSyntaxValidPR,coursePRExact,syntaxCourseExact]

/-- On all naturals, malformed syntax is rejected by the literal PR
validator. This is syntax validity only, not the indexed evaluation
receipt guard of a particular order. -/
theorem addressSyntaxOne (n : Nat) : unary addressSyntaxValidPR n=1 ↔ ∃ (a : Address), a.code=n := by
  rw [addressSyntaxValidExact]
  constructor
  · intro h
    cases e : Address.decode n with
    | none => simp [canonicalBit,e] at h
    | some a => exact ⟨a,Address.decodeSound e⟩
  · rintro ⟨a,rfl⟩
    simp [canonicalBit,Address.decodeCode]

/-- The exact literal total comparison on every numerical code,
including malformed addresses. The validity of actual order positions
is separately witnessed by computation receipts. -/
def addressTotalComparePR : PR 2 :=
  chooseZero (one addressSyntaxValidPR (.proj 0)) .zero
    (chooseZero (one addressSyntaxValidPR (.proj 1)) .zero addressComparePR)

theorem addressTotalCompareExact (a b : Nat) :
    test addressTotalComparePR a b = if Address.numericBefore a b then 1 else 0 := by
  unfold addressTotalComparePR test
  rw [runChoose,runOne,runChoose,runOne]
  change (if unary addressSyntaxValidPR a=0 then 0 else
    if unary addressSyntaxValidPR b=0 then 0 else test addressComparePR a b) = _
  rw [addressSyntaxValidExact,addressSyntaxValidExact]
  cases ha : Address.decode a <;> cases hb : Address.decode b <;>
    simp [canonicalBit,ha,hb,Address.numericBefore]
  simpa [Address.numericBefore,ha,hb] using addressComparePRNumeric ha hb

#print axioms addressSyntaxOne
#print axioms addressTotalCompareExact
end NativeLongAsk.OrderSemantic