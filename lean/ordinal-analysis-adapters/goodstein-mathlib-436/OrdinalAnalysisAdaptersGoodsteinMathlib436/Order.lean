import OrdinalAnalysisAdaptersGoodsteinMathlib436.Blocks

/-! Numerical and ordinary ordinal comparison agree for block-CNF
terms whose positive coefficients are below the chosen finite base. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.BlockTerm
open _root_.Ordinal
open scoped _root_.Ordinal

def TailBound (b : Nat) : BlockTerm → Prop
  | .zero => True
  | .block e _ r => r.eval b < b^e.eval b

theorem evalCoeffUpper (b : Nat) (e r : BlockTerm) (d : Nat)
    (tail : r.eval b<b^e.eval b) :
    (block e d r).eval b < b^e.eval b*(d+1) := by
  simp only [eval,Nat.mul_add,Nat.mul_one]
  exact Nat.add_lt_add_left tail _

theorem evalHeadUpper (b : Nat) (e r : BlockTerm) (d : Nat)
    (valid : Valid b (.block e d r)) (tail : r.eval b<b^e.eval b) :
    (block e d r).eval b < b^(e.eval b+1) := by
  rw [Nat.pow_succ]
  exact (evalCoeffUpper b e r d tail).trans_le
    (Nat.mul_le_mul_left _ valid.2.2.1)

def Comparison (b : Nat) (a c : BlockTerm) : Prop :=
  (a.eval b<c.eval b ↔ a.ord<c.ord) ∧ (a.eval b=c.eval b ↔ a.ord=c.ord)

theorem cmpTrue {b : Nat} {a c : BlockTerm} (hn : a.eval b<c.eval b) (ho : a.ord<c.ord) :
    Comparison b a c := ⟨iff_of_true hn ho,iff_of_false (ne_of_lt hn) (ne_of_lt ho)⟩

theorem cmpFalse {b : Nat} {a c : BlockTerm} (hn : c.eval b<a.eval b) (ho : c.ord<a.ord) :
    Comparison b a c := ⟨iff_of_false (not_lt_of_gt hn) (not_lt_of_gt ho),iff_of_false (ne_of_gt hn) (ne_of_gt ho)⟩

theorem cmpBlocks {b : Nat} (hb : 1<b) (e r f s : BlockTerm) (d k : Nat)
    (ha : Valid b (.block e d r)) (hc : Valid b (.block f k s))
    (ba : TailBound b (.block e d r)) (bc : TailBound b (.block f k s))
    (heads : Comparison b e f) (revHeads : Comparison b f e)
    (tails : Comparison b r s) :
    Comparison b (.block e d r) (.block f k s) := by
  rcases lt_trichotomy e.ord f.ord with h|h|h
  · have en := heads.1.mpr h
    apply cmpTrue
    · exact (evalHeadUpper b e r d ha ba).trans_le
        ((Nat.pow_le_pow_right (by omega : 0<b) (show e.eval b+1≤f.eval b by omega)).trans (evalLower f s k hc))
    · exact (ordHeadUpper b e r d ha).trans_le
        (((opow_le_opow_iff_right one_lt_omega0).mpr ((Order.succ_le_iff).mpr h)).trans (ordLower b f s k hc))
  · have en := heads.2.mpr h
    rcases Nat.lt_trichotomy d k with dk|dk|dk
    · apply cmpTrue
      · apply (evalCoeffUpper b e r d ba).trans_le
        rw [en]
        exact (Nat.mul_le_mul_left _ dk).trans (Nat.le_add_right _ _)
      · apply (ordCoeffUpper b e r d ha).trans_le
        rw [h,ord_block]
        exact (mul_le_mul_right (Nat.cast_le.2 dk) _).trans le_self_add
    · subst k
      unfold Comparison at *
      simp only [eval,ord_block,en,h,add_lt_add_iff_left,add_left_cancel_iff]
      exact tails
    · apply cmpFalse
      · apply (evalCoeffUpper b f s k bc).trans_le
        rw [←en]
        exact (Nat.mul_le_mul_left _ dk).trans (Nat.le_add_right _ _)
      · apply (ordCoeffUpper b f s k hc).trans_le
        rw [←h,ord_block]
        exact (mul_le_mul_right (Nat.cast_le.2 dk) _).trans le_self_add
  · have en := revHeads.1.mpr h
    apply cmpFalse
    · exact (evalHeadUpper b f s k hc bc).trans_le
        ((Nat.pow_le_pow_right (by omega : 0<b) (show f.eval b+1≤e.eval b by omega)).trans (evalLower e r d ha))
    · exact (ordHeadUpper b f s k hc).trans_le
        (((opow_le_opow_iff_right one_lt_omega0).mpr ((Order.succ_le_iff).mpr h)).trans (ordLower b e r d ha))

/-- Tail bounds and exact comparison are simultaneous: the only recursive
comparisons needed for the tail bound are between proper exponent subterms. -/
theorem boundsAndComparison (b : Nat) (hb : 1<b) (n : Nat) :
    (∀ t : BlockTerm, sizeOf t≤n → Valid b t → TailBound b t) ∧
    (∀ a c : BlockTerm, sizeOf a+sizeOf c≤n → Valid b a → Valid b c → Comparison b a c) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    constructor
    · intro t sz valid
      cases t with
      | zero => trivial
      | block e d r =>
        change r.eval b<b^e.eval b
        cases r with
        | zero => exact Nat.pow_pos (by omega : 0<b)
        | block f k s =>
          have rn : sizeOf (.block f k s : BlockTerm)<n := by simp at sz ⊢; omega
          have en : sizeOf f+sizeOf e<n := by simp at sz; omega
          have htail := (ih _ rn).1 (.block f k s) (Nat.le_refl _) valid.2.2.2.1
          have ordlt : f.ord<e.ord := by
            apply (opow_lt_opow_iff_right one_lt_omega0).mp
            exact (ordLower b f s k valid.2.2.2.1).trans_lt valid.2.2.2.2
          have evlt := ((ih _ en).2 f e (Nat.le_refl _) valid.2.2.2.1.1 valid.1).1.mpr ordlt
          exact (evalHeadUpper b f s k valid.2.2.2.1 htail).trans_le
            (Nat.pow_le_pow_right (by omega : 0<b) (show f.eval b+1≤e.eval b by omega))
    · intro a c sz ha hc
      cases a with
      | zero =>
        cases c with
        | zero => simp [Comparison,eval]
        | block f k s => exact cmpTrue (evalPos hb f s k hc) (ordPos f s k hc)
      | block e d r =>
        cases c with
        | zero => exact cmpFalse (evalPos hb e r d ha) (ordPos e r d ha)
        | block f k s =>
          have h1 : sizeOf (.block e d r : BlockTerm)<n := by simp at sz ⊢; omega
          have h2 : sizeOf (.block f k s : BlockTerm)<n := by simp at sz ⊢; omega
          have h3 : sizeOf e+sizeOf f<n := by simp at sz; omega
          have h4 : sizeOf f+sizeOf e<n := by omega
          have h5 : sizeOf r+sizeOf s<n := by simp at sz; omega
          exact cmpBlocks hb e r f s d k ha hc
            ((ih _ h1).1 _ (Nat.le_refl _) ha) ((ih _ h2).1 _ (Nat.le_refl _) hc)
            ((ih _ h3).2 _ _ (Nat.le_refl _) ha.1 hc.1)
            ((ih _ h4).2 _ _ (Nat.le_refl _) hc.1 ha.1)
            ((ih _ h5).2 _ _ (Nat.le_refl _) ha.2.2.2.1 hc.2.2.2.1)

theorem exactComparison {b : Nat} (hb : 1<b) (a c : BlockTerm) (ha : Valid b a) (hc : Valid b c) :
    Comparison b a c :=
  (boundsAndComparison b hb (sizeOf a+sizeOf c)).2 a c (Nat.le_refl _) ha hc

#print axioms boundsAndComparison
#print axioms exactComparison
end OrdinalProperties.Goodstein.BlockTerm
