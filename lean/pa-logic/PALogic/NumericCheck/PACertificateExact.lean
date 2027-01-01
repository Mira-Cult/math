import PALogic.NumericCheck.PACertificatePR

/-! Local semantic equations for the literal PA proof-checker. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck
open NumericSyntax Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

variable {k : Nat}
theorem allBitsExact (g : List (PR k)) (xs : Fin k→Nat) :
    (allBits g).eval xs = if ∀ f∈g, f.eval xs≠0 then 1 else 0 := by
  classical
  induction g with
  | nil => simp [allBits,runConstant]
  | cons a g ih =>
    rw [allBits,runChoose,ih]
    by_cases h : a.eval xs=0 <;> simp [h,PR.eval]

theorem checkedExact (n : Nat) (g : List (PR 2)) (h p : PR 2) (tag : Nat) (w : Word) (s : Nat) :
    test (checked n g h p) (Aperture.Batch.encode tag (pack w)) s =
      if w.length=n ∧ ∀ f∈g, test f (Aperture.Batch.encode tag (pack w)) s≠0 then
        Aperture.Batch.encode (test h (Aperture.Batch.encode tag (pack w)) s) (test p (Aperture.Batch.encode tag (pack w)) s) else 0 := by
  classical
  unfold test checked
  rw [runChoose,allBitsExact,runPair]
  have v : (eqBit (one wordLengthPR payload) (constant n)).eval (cons (Aperture.Batch.encode tag (pack w)) (cons s Fin.elim0)) = if w.length=n then 1 else 0 := by
    rw [eqBit,runEq,runConstant,runOne]
    unfold payload
    rw [runOne,runSecond]
    change (if unary wordLengthPR (Aperture.Batch.decode (Aperture.Batch.encode tag (pack w))).2=n then 1 else 0) = _
    rw [decoded,wordLengthExact]
  simp only [List.mem_cons,forall_eq_or_imp,v]
  by_cases hw : w.length=n
  · have hn : (1:Nat) ≠ 0 := by decide
    simp only [hw,↓reduceIte,true_and]
    by_cases hg : ∀ f∈g, f.eval (cons (Aperture.Batch.encode tag (pack w)) (cons s Fin.elim0)) ≠ 0
    · rw [ite_eq_left (And.intro hn hg),ite_eq_right hn,ite_eq_left hg]
    · have hng : ¬ ((1:Nat) ≠ 0 ∧ ∀ f∈g, f.eval (cons (Aperture.Batch.encode tag (pack w)) (cons s Fin.elim0)) ≠ 0) := fun h => hg h.2
      rw [ite_eq_right hng,ite_eq_left rfl,ite_eq_right hg]
      rfl
  · simp [hw,PR.eval]

theorem fldExact (i tag : Nat) (w : Word) (s : Nat) :
    test (fld i) (Aperture.Batch.encode tag (pack w)) s = (w[i]?).getD 0 := by
  unfold test fld payload
  rw [runTwo,runConstant,runOne,runSecond]
  change test wordGetDPR i (Aperture.Batch.decode (Aperture.Batch.encode tag (pack w))).2 = _
  rw [decoded,wordGetDExact]

theorem termOKYes (a : Term) : unary termValidPR (encodeTerm a)=1 := (termValidExact _).mpr ⟨a,rfl⟩
theorem formOKYes (a : Form) : unary formValidPR (encodeFormula a)=1 := (formValidExact _).mpr ⟨a,rfl⟩

theorem termOKBit (a : Nat) : unary termValidPR a=0 ∨ unary termValidPR a=1 := by
  unfold termValidPR unary;rw [runChoose,runEq,runConstant];split
  · exact .inl rfl
  · split <;> simp [PR.eval]
theorem formOKBit (a : Nat) : unary formValidPR a=0 ∨ unary formValidPR a=1 := by
  unfold formValidPR unary;rw [runChoose,runEq,runConstant];split
  · exact .inl rfl
  · split <;> simp [PR.eval]

theorem termOKNonzero (a : Nat) : unary termValidPR a≠0 ↔ ∃ t, encodeTerm t=a := by
  rw [← termValidExact];rcases termOKBit a with h|h <;> simp [h]
theorem formOKNonzero (a : Nat) : unary formValidPR a≠0 ↔ ∃ p, encodeFormula p=a := by
  rw [← formValidExact];rcases formOKBit a with h|h <;> simp [h]

theorem priorRow (n i : Nat) (h : i<n) :
    ((unpack (pack (valueTable step n)))[n-1-i]?).getD 0 = unary rows i := by
  rw [unpack_pack,valueTableLookup _ _ _ h,rows,coursePRExact];rfl

-- A small normalization lemma for numerical operations used in the local rules.
theorem eval_tagged (tag : Nat) (a : PR k) (xs) : (tagged tag a).eval xs = Aperture.Batch.encode tag (a.eval xs) := by rw [tagged,runPair,runConstant]
theorem eval_bin (tag : Nat) (a b : PR k) (xs) : (bin tag a b).eval xs = Aperture.Batch.encode tag (Aperture.Batch.encode (a.eval xs) (b.eval xs)) := by rw [bin,eval_tagged,runPair]
theorem eval_max (a b : PR k) (xs) : (maxPR a b).eval xs = max (a.eval xs) (b.eval xs) := by rw [maxPR,runLt];split <;> omega

theorem eval_raw (a : PR k) (xs) : (raw a).eval xs = (Aperture.Batch.decode (a.eval xs)).2 := by rw [raw,runOne,runSecond]
theorem eval_ht (a : PR k) (xs) : (ht a).eval xs = (Aperture.Batch.decode (a.eval xs)).1 := by rw [ht,runOne,runFirst]

#print axioms checkedExact
end PALogic.Spec.PA.Certificate.NumericalCheck
