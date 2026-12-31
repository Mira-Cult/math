import OrdinalAnalysisAdaptersGoodsteinMathlib436.Order

/-! Reconstruct the exact hereditary base readout from the same bounded
positional digits as the numerical simulator.  The existing PA CNF is
its ordinal denotation. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BlockTerm
open _root_.Ordinal
open scoped _root_.Ordinal

def digit (b n i : Nat) : Nat := n/b^i%b

def digitBlocks (b n : Nat) (f : Nat → BlockTerm) : Nat → BlockTerm
  | 0 => .zero
  | k+1 => if digit b n k=0 then digitBlocks b n f k
    else .block (f k) (digit b n k) (digitBlocks b n f k)

theorem digitBlocksCongr (b n k : Nat) (f g : Nat → BlockTerm)
    (same : ∀ i<k, f i=g i) : digitBlocks b n f k=digitBlocks b n g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [digitBlocks]
    rw [ih (fun i lt => same i (Nat.lt_succ_of_lt lt)),same k (Nat.lt_succ_self k)]

theorem digitBlocksEval (b c n k : Nat) (f : Nat → BlockTerm) :
    (digitBlocks b n f k).eval c = ((List.range k).map fun e => digit b n e*c^(f e).eval c).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    by_cases h : digit b n k=0
    · simp [digitBlocks,h,ih]
    · simp [digitBlocks,h,eval,ih,Nat.add_comm,Nat.mul_comm]

theorem nativeDigitSum (b n k : Nat) :
    ((List.range k).map fun e => digit b n e*b^e).sum = n%b^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [ih,Nat.pow_succ,Nat.mod_mul]
    simp [digit,Nat.mul_comm]

theorem digitNative (b n k : Nat) (f : Nat→BlockTerm)
    (good : ∀ i<k, (f i).eval b=i) : (digitBlocks b n f k).eval b = n%b^k := by
  rw [digitBlocksEval,←nativeDigitSum]
  congr 1
  apply List.map_congr_left
  intro i mem
  rw [good i (List.mem_range.mp mem)]

theorem digitBlockProperties (b n k : Nat) (f : Nat→BlockTerm) (hb : 1<b) :
    (∀ i<k, Valid b (f i) ∧ (f i).eval b=i) →
    Valid b (digitBlocks b n f k) ∧
    ∀ j≥k, Valid b (f j) → (f j).eval b=j →
      (digitBlocks b n f k).ord < ω^(f j).ord := by
  induction k with
  | zero =>
    intro _
    exact ⟨trivial,fun _ _ _ _ => opow_pos _ omega0_pos⟩
  | succ k ih =>
    intro good
    obtain ⟨vp,pre⟩ := ih (fun i h => good i (Nat.lt_succ_of_lt h))
    have vk := good k (Nat.lt_succ_self k)
    by_cases z : digit b n k=0
    · simpa only [digitBlocks,z,ite_true] using
        (show Valid b (digitBlocks b n f k) ∧ ∀ j≥k+1, Valid b (f j) → (f j).eval b=j →
          (digitBlocks b n f k).ord<ω^(f j).ord from
          ⟨vp,fun j hj vj ej => pre j (by omega) vj ej⟩)
    · have pos : 0<digit b n k := Nat.pos_of_ne_zero z
      have lt : digit b n k<b := Nat.mod_lt _ (by omega)
      have valid : Valid b (.block (f k) (digit b n k) (digitBlocks b n f k)) :=
        ⟨vk.1,pos,lt,vp,pre k (Nat.le_refl _) vk.1 vk.2⟩
      simp only [digitBlocks,z,ite_false]
      refine ⟨valid,?_⟩
      intro j hj vj ej
      have le : (f k).ord<(f j).ord :=
        (exactComparison hb (f k) (f j) vk.1 vj).1.mp (by rw [vk.2,ej]; omega)
      exact (ordHeadUpper b _ _ _ valid).trans_le
        ((opow_le_opow_iff_right one_lt_omega0).mpr ((Order.succ_le_iff).mpr le))

def termHistory (b : Nat) : Nat → List BlockTerm
  | 0 => []
  | k+1 => let h:=termHistory b k
    h ++ [digitBlocks b k (fun e => h.getD e .zero) k]

def readout (b n : Nat) : BlockTerm :=
  digitBlocks b n (fun e => (termHistory b n).getD e .zero) n

theorem termHistoryExact (b n : Nat) : termHistory b n = (List.range n).map (readout b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append]
    simp only [termHistory,List.map_cons,List.map_nil]
    rw [←ih]
    rfl

theorem readoutEq (b n : Nat) : readout b n = digitBlocks b n (readout b) n := by
  unfold readout
  apply digitBlocksCongr
  intro i hi
  rw [termHistoryExact]
  simp [hi,readout]

theorem readoutCorrect (b : Nat) (hb : 1<b) (n : Nat) :
    Valid b (readout b n) ∧ (readout b n).eval b=n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have good : ∀ i<n, Valid b (readout b i) ∧ (readout b i).eval b=i := ih
    constructor
    · rw [readoutEq]
      exact (digitBlockProperties b n n (readout b) hb good).1
    · rw [readoutEq,digitNative b n n (readout b) (fun i hi => (good i hi).2)]
      exact Nat.mod_eq_of_lt (Nat.lt_pow_self hb)

theorem readoutHigher (b c n : Nat) : (readout b n).eval c = baseChange (b,c) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [readoutEq,digitBlocksEval,pureDigitRecurrence]
    congr 1
    apply List.map_congr_left
    intro i mem
    rw [ih i (List.mem_range.mp mem)]
    rfl

theorem preservation (b c n : Nat) (hb : 1<b) (bc : b≤c) :
    (readout b n).ord=(readout c (baseChange (b,c) n)).ord := by
  have hc : 1<c := hb.trans_le bc
  have v1 := validGrow bc _ (readoutCorrect b hb n).1
  have v2 := readoutCorrect c hc (baseChange (b,c) n)
  apply (exactComparison hc _ _ v1 v2.1).2.mp
  rw [readoutHigher,v2.2]

#print axioms nativeDigitSum
#print axioms readoutCorrect
#print axioms readoutHigher
#print axioms preservation
end OrdinalProperties.Goodstein
