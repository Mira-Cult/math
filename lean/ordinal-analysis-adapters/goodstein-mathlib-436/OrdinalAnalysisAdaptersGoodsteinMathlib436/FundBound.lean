import OrdinalAnalysisAdaptersGoodsteinMathlib436.HardyLower

/-! Bounded-coefficient domination by the published fundamental step.
The strict limit case is proved directly on the last CNF block, not
assumed from a global monotonicity theorem for Hardy functions. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BeeperPA.Ordinal
open BlockTerm
open _root_.Ordinal
open scoped _root_.Ordinal

theorem fundOfPred (a p : RawE0) (n : Nat) (eq : E0.predSuccRaw a=some p) : E0.rawFund n a=p := by
  cases a with
  | zero => simp [E0.predSuccRaw] at eq
  | cons e r =>
    cases r with
    | zero =>
      cases e with
      | zero => exact (Option.some.inj eq)
      | cons f s => simp [E0.predSuccRaw] at eq
    | cons f s =>
      simp only [E0.predSuccRaw] at eq
      cases z : E0.predSuccRaw (.cons f s) with
      | none => rw [z] at eq; contradiction
      | some q =>
        rw [z] at eq
        have ep : RawE0.cons e q=p := Option.some.inj eq
        simp only [E0.rawFund]
        rw [fundOfPred (.cons f s) q n z,ep]
termination_by sizeOf a

theorem headBelow {b : Nat} (f u e : BlockTerm) (k : Nat) (v : Valid b (.block f k u))
    (lt : f.ord<e.ord) : (block f k u).ord<ω^e.ord :=
  (ordHeadUpper b f u k v).trans_le
    ((opow_le_opow_iff_right one_lt_omega0).mpr ((Order.succ_le_iff).mpr lt))

theorem headFromBelow {b : Nat} (f u e : BlockTerm) (k : Nat) (v : Valid b (.block f k u))
    (lt : (block f k u).ord<ω^e.ord) : f.ord<e.ord :=
  (opow_lt_opow_iff_right one_lt_omega0).mp ((ordLower b f u k v).trans_lt lt)

theorem headLeOfOrdLt {b : Nat} (e r f u : BlockTerm) (d k : Nat)
    (ve : Valid b (.block e d r)) (vf : Valid b (.block f k u))
    (lt : (block f k u).ord<(block e d r).ord) : f.ord≤e.ord := by
  apply le_of_not_gt
  intro gt
  exact (not_lt_of_ge ((headBelow e r f d ve gt).le.trans (ordLower b f u k vf))) lt

theorem coeffLeOfOrdLt {b : Nat} (e r f u : BlockTerm) (d k : Nat)
    (ve : Valid b (.block e d r)) (_vf : Valid b (.block f k u))
    (eq : f.ord=e.ord) (lt : (block f k u).ord<(block e d r).ord) : k≤d := by
  apply Nat.le_of_not_gt
  intro gt
  have sm := ordCoeffUpper b e r d ve
  have z : ω^e.ord*((d+1 : Nat):Ordinal.{0}) ≤ (block f k u).ord := by
    rw [ord_block,eq]
    exact (mul_le_mul_right (Nat.cast_le.2 gt) _).trans le_self_add
  exact (not_lt_of_ge (sm.le.trans z)) lt

/-- A singleton whose exponent is nonzero. In the limit-exponent case
we ask only for the strict bound on its proper exponent subterm. -/
theorem singletonLimitBound (b : Nat) (hb : 1<b) (e t : BlockTerm)
    (_ve : Valid b e) (vt : Valid b t) (nonzero : e.raw≠.zero)
    (lt : t.ord<ω^e.ord)
    (recursive : E0.predSuccRaw e.raw=none → ∀ f : BlockTerm, Valid b f → f.ord<e.ord →
      f.ord<(E0.rawFund (b-1) e.raw).value) :
    t.ord<(E0.rawFund (b-1) (.cons e.raw .zero)).value := by
  cases he : e.raw with
  | zero => exact False.elim (nonzero he)
  | cons q s =>
    cases pe : E0.predSuccRaw e.raw with
    | some p =>
      have ep : e.ord=p.value+1 := RawE0.pred_value _ _ pe
      have eq : E0.predSuccRaw (.cons q s)=some p := he ▸ pe
      simp only [E0.rawFund,eq,RawE0.repeat_value]
      rw [Nat.sub_add_cancel (by omega : 1≤b)]
      cases t with
      | zero =>
        rw [ord_zero]
        exact (opow_pos _ omega0_pos).trans_le (Ordinal.le_mul_left _ (by exact_mod_cast (by omega : 0<b)))
      | block f k u =>
        have h := headFromBelow f u e k vt lt
        rw [ep] at h
        have fl : f.ord≤p.value := (Order.lt_succ_iff).mp h
        apply (ordCoeffUpper b f u k vt).trans_le
        calc
          ω^f.ord*((k+1 : Nat):Ordinal.{0}) ≤ ω^p.value*((k+1 : Nat):Ordinal.{0}) :=
            mul_le_mul_left ((opow_le_opow_iff_right one_lt_omega0).mpr fl) _
          _ ≤ _ := mul_le_mul_right (Nat.cast_le.2 vt.2.2.1) _
    | none =>
      have eq : E0.predSuccRaw (.cons q s)=none := he ▸ pe
      simp only [E0.rawFund,eq,RawE0.value,add_zero]
      cases t with
      | zero => exact opow_pos _ omega0_pos
      | block f k u =>
        have h := recursive pe f vt.1 (headFromBelow f u e k vt lt)
        exact (ordHeadUpper b f u k vt).trans_le
          ((opow_le_opow_iff_right one_lt_omega0).mpr ((Order.succ_le_iff).mpr (by simpa only [he] using h)))

/-- Strict bounded-coefficient domination in the limit case. The
source term and proposed lower name are both actual base-b terms. -/
theorem limitBoundSized (b : Nat) (hb : 1<b) (N : Nat) :
    ∀ s : BlockTerm, sizeOf s≤N → Valid b s → s.raw≠.zero → E0.predSuccRaw s.raw=none →
    ∀ t : BlockTerm, Valid b t → t.ord<s.ord →
    t.ord<(E0.rawFund (b-1) s.raw).value := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro s size vs nz lim t vt lt
    cases s with
    | zero => exact False.elim (nz rfl)
    | block e d r =>
      have ve := vs.1
      have vr := vs.2.2.2.1
      by_cases rz : r.raw=.zero
      · have er : e.raw≠.zero := by
          intro zero
          cases d with
          | zero => exact False.elim (Nat.not_lt_zero _ vs.2.1)
          | succ d =>
            change E0.predSuccRaw (prepend e.raw (d+1) r.raw)=none at lim
            rw [rz,singletonPred,zero] at lim
            simp at lim
        have singleton (q : BlockTerm) (vq : Valid b q) (sm : q.ord<ω^e.ord) :
            q.ord<(E0.rawFund (b-1) (.cons e.raw .zero)).value := by
          apply singletonLimitBound b hb e q ve vq er sm
          intro lm f vf hf
          exact (ih (sizeOf e) (by simp at size; omega)) e (Nat.le_refl _) ve er lm f vf hf
        have ro : r.ord=0 := by simp [ord,rz,RawE0.value]
        cases d with
        | zero => exact False.elim (Nat.not_lt_zero _ vs.2.1)
        | succ d =>
          change t.ord<(E0.rawFund (b-1) (prepend e.raw (d+1) r.raw)).value
          rw [rz,singletonFund,prepend_value]
          have boundUnder (q : BlockTerm) (vq : Valid b q) (sm : q.ord<ω^e.ord) :
              q.ord<ω^e.ord*(d:Ordinal.{0})+(E0.rawFund (b-1) (.cons e.raw .zero)).value :=
            (singleton q vq sm).trans_le le_add_self
          cases t with
          | zero => exact boundUnder .zero vt (opow_pos _ omega0_pos)
          | block f k u =>
            rcases lt_or_eq_of_le (headLeOfOrdLt e r f u (d+1) k vs vt lt) with less|equal
            · exact boundUnder _ vt (headBelow f u e k vt less)
            · have kl : k<d+1 := by
                apply Nat.lt_of_not_ge
                intro h
                apply (not_lt_of_ge ?_) lt
                rw [ord_block,ro,add_zero,ord_block,equal]
                exact (mul_le_mul_right (Nat.cast_le.2 h) _).trans le_self_add
              rcases lt_or_eq_of_le (show k≤d by omega) with less|equalD
              · have le : ω^f.ord*((k+1 : Nat):Ordinal.{0})≤ω^e.ord*(d:Ordinal.{0}) := by
                  rw [equal]
                  exact mul_le_mul_right (Nat.cast_le.2 less) _
                exact (ordCoeffUpper b f u k vt).trans_le (le.trans le_self_add)
              · subst k
                rw [ord_block,equal]
                exact add_lt_add_right (singleton u vt.2.2.2.1 (by simpa only [equal] using vt.2.2.2.2)) _
      · change E0.predSuccRaw (prepend e.raw d r.raw)=none at lim
        rw [prependPred _ _ rz] at lim
        have nr : E0.predSuccRaw r.raw=none := by
          cases rr : E0.predSuccRaw r.raw with
          | none => rfl
          | some q => rw [rr] at lim; contradiction
        change t.ord<(E0.rawFund (b-1) (prepend e.raw d r.raw)).value
        rw [prependFund _ _ rz,prepend_value]
        have low : ω^e.ord ≤ ω^e.ord*(d:Ordinal.{0}) :=
          Ordinal.le_mul_left _ (by exact_mod_cast vs.2.1)
        cases t with
        | zero => exact (opow_pos _ omega0_pos).trans_le (low.trans le_self_add)
        | block f k u =>
          rcases lt_or_eq_of_le (headLeOfOrdLt e r f u d k vs vt lt) with less|equal
          · exact (headBelow f u e k vt less).trans_le (low.trans le_self_add)
          · rcases lt_or_eq_of_le (coeffLeOfOrdLt e r f u d k vs vt equal lt) with less|equalD
            · have le : ω^f.ord*((k+1 : Nat):Ordinal.{0})≤ω^e.ord*(d:Ordinal.{0}) := by
                rw [equal]
                exact mul_le_mul_right (Nat.cast_le.2 less) _
              exact (ordCoeffUpper b f u k vt).trans_le (le.trans le_self_add)
            · subst k
              have hl : u.ord<r.ord := by
                rw [ord_block,ord_block,equal] at lt
                exact lt_of_add_lt_add_left lt
              have strict := (ih (sizeOf r) (by simp at size; omega)) r (Nat.le_refl _) vr rz nr u vt.2.2.2.1 hl
              rw [ord_block,equal]
              exact add_lt_add_right strict _

theorem limitBound (b : Nat) (hb : 1<b) (s : BlockTerm) (vs : Valid b s)
    (nz : s.raw≠.zero) (lim : E0.predSuccRaw s.raw=none)
    (t : BlockTerm) (vt : Valid b t) (lt : t.ord<s.ord) :
    t.ord<(E0.rawFund (b-1) s.raw).value :=
  limitBoundSized b hb (sizeOf s) s (Nat.le_refl _) vs nz lim t vt lt

theorem boundedBelowFund (b : Nat) (hb : 1<b) (s t : BlockTerm) (vs : Valid b s) (vt : Valid b t)
    (lt : t.ord<s.ord) : t.ord≤(E0.rawFund (b-1) s.raw).value := by
  have nz : s.raw≠.zero := by
    intro z
    change t.ord<s.raw.value at lt
    rw [z,RawE0.value] at lt
    exact (not_lt_of_ge zero_le) lt
  cases pe : E0.predSuccRaw s.raw with
  | none => exact (limitBound b hb s vs nz pe t vt lt).le
  | some p =>
    rw [fundOfPred s.raw p _ pe]
    change t.ord<s.raw.value at lt
    rw [RawE0.pred_value _ _ pe] at lt
    exact (Order.lt_succ_iff).mp lt

#print axioms limitBound
#print axioms boundedBelowFund
end OrdinalProperties.Goodstein
