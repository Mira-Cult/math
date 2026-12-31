import OrdinalAnalysisAdaptersGoodsteinMathlib436.Tower

/-! Compatibility of the actual next-base maximal predecessor with
published PA fundamental sequences.  This gives a local Hardy-step
comparison, not yet a theorem comparing the full Hardy function. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BeeperPA.Ordinal
open BlockTerm
open _root_.Ordinal
open scoped _root_.Ordinal

theorem prependNonzero (e r : RawE0) (h : r≠.zero) (d : Nat) : prepend e d r≠.zero := by
  cases d with
  | zero => exact h
  | succ d => simp [prepend]

theorem prependPred (e r : RawE0) (h : r≠.zero) (d : Nat) :
    E0.predSuccRaw (prepend e d r) = (E0.predSuccRaw r).map (prepend e d) := by
  induction d with
  | zero => cases h' : E0.predSuccRaw r <;> simp [prepend,h']
  | succ d ih =>
    have nonzero := prependNonzero e r h d
    cases h' : prepend e d r with
    | zero => exact False.elim (nonzero h')
    | cons f s =>
      unfold prepend
      rw [h']
      simp only [E0.predSuccRaw]
      rw [←h',ih]
      cases E0.predSuccRaw r <;> rfl

theorem prependFund (e r : RawE0) (h : r≠.zero) (d n : Nat) :
    E0.rawFund n (prepend e d r) = prepend e d (E0.rawFund n r) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have nonzero := prependNonzero e r h d
    cases h' : prepend e d r with
    | zero => exact False.elim (nonzero h')
    | cons f s =>
      unfold prepend
      rw [h']
      simp only [E0.rawFund]
      rw [←h',ih]

theorem splitLast (e : RawE0) (d : Nat) : prepend e (d+1) .zero=prepend e d (.cons e .zero) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change RawE0.cons e (prepend e (d+1) .zero) = RawE0.cons e (prepend e d (.cons e .zero))
    rw [ih]

theorem singletonPred (e : RawE0) (d : Nat) :
    E0.predSuccRaw (prepend e (d+1) .zero) =
      if e=.zero then some (prepend e d .zero) else none := by
  rw [splitLast,prependPred e (.cons e .zero) (by simp)]
  cases e <;> simp [E0.predSuccRaw]

theorem prependRepeat (e : RawE0) (d : Nat) : prepend e d .zero=E0.repeatOmega e d := by
  induction d with
  | zero => rfl
  | succ d ih => change RawE0.cons e (prepend e d .zero)=RawE0.cons e (E0.repeatOmega e d); rw [ih]

theorem singletonFund (e : RawE0) (d n : Nat) :
    E0.rawFund n (prepend e (d+1) .zero)=prepend e d (E0.rawFund n (.cons e .zero)) := by
  rw [splitLast,prependFund e (.cons e .zero) (by simp)]

theorem validRawNonzero {b : Nat} (t : BlockTerm) (h : Valid b t) (nz : t≠.zero) : t.raw≠.zero := by
  cases t with
  | zero => exact False.elim (nz rfl)
  | block e d r =>
    intro eq
    have z : (BlockTerm.block e d r).ord=0 := by simp [ord,eq,RawE0.value]
    exact (ne_of_gt (ordPos e r d h)) z

theorem predStrict (a p : RawE0) (h : E0.predSuccRaw a=some p) : p.value<a.value := by
  have eq := RawE0.pred_value a p h
  -- pred_value is the exact right-successor equation, so the cut is strict.
  rw [eq]
  exact lt_add_one _

theorem fundStrict (a : RawE0) (h : a.isCNF=true) (nz : a≠.zero) (n : Nat) :
    (E0.rawFund n a).value<a.value := by
  obtain ⟨ok,lt⟩ := E0.rawFund_props n a h nz
  exact (RawE0.compare_cnf _ _ ok h).mp lt

/-- A predecessor of a bounded actual PA CNF is represented at the same
base by deleting its last zero-exponent copy. -/
theorem predRepresented (b : Nat) (t : BlockTerm) (h : Valid b t)
    (p : RawE0) (eq : E0.predSuccRaw t.raw=some p) :
    ∃ u : BlockTerm, Valid b u ∧ u.raw=p := by
  induction t generalizing p with
  | zero => simp [raw,E0.predSuccRaw] at eq
  | block e d r ie ir =>
    have ve := h.1
    have vr := h.2.2.2.1
    by_cases rz : r=.zero
    · subst r
      cases d with
      | zero => exact False.elim (Nat.not_lt_zero _ h.2.1)
      | succ d =>
        change E0.predSuccRaw (prepend e.raw (d+1) .zero)=some p at eq
        rw [singletonPred] at eq
        by_cases ez : e.raw=.zero
        · simp only [ez,ite_true] at eq
          have pe := Option.some.inj eq
          cases d with
          | zero => exact ⟨.zero,trivial,pe⟩
          | succ d =>
            refine ⟨.block e (d+1) .zero, ⟨ve,by omega,by exact Nat.lt_of_succ_lt h.2.2.1,trivial,opow_pos _ omega0_pos⟩,?_⟩
            change prepend e.raw (d+1) .zero = p
            rw [ez,pe]
        · simp only [ez,ite_false] at eq
          contradiction
    · have nz := validRawNonzero r vr rz
      change E0.predSuccRaw (prepend e.raw d r.raw)=some p at eq
      rw [prependPred _ _ nz] at eq
      cases res : E0.predSuccRaw r.raw with
      | none => simp [res] at eq
      | some rr =>
        rw [res] at eq
        have pe : prepend e.raw d rr=p := Option.some.inj eq
        obtain ⟨u,hu,eu⟩ := ir vr rr res
        have sm : u.ord<r.ord := by
          unfold ord
          rw [eu]
          exact predStrict _ _ res
        exact ⟨.block e d u,⟨ve,h.2.1,h.2.2.1,hu,sm.trans h.2.2.2.2⟩,by rw [raw,eu,pe]⟩

/-- The exact raw fundamental sequence at index n stays in the larger
base provided its new coefficient n+1 fits. -/
theorem fundRepresented (b c n : Nat) (bc : b≤c) (fit : n+1<c) (t : BlockTerm)
    (h : Valid b t) : ∃ u : BlockTerm, Valid c u ∧ u.raw=E0.rawFund n t.raw := by
  induction t with
  | zero => exact ⟨.zero,trivial,rfl⟩
  | block e d r ie ir =>
    have ve := h.1
    have vr := h.2.2.2.1
    have ec := validGrow bc _ ve
    by_cases rz : r=.zero
    · subst r
      have hc : 1<c := lt_of_le_of_lt (by omega) fit
      have singleton : ∃ v : BlockTerm, Valid c v ∧ v.raw=E0.rawFund n (.cons e.raw .zero) := by
        cases er : e.raw with
        | zero => exact ⟨.zero,trivial,by simp [E0.rawFund,raw]⟩
        | cons f s =>
          cases pe : E0.predSuccRaw e.raw with
          | some p =>
            obtain ⟨u,vu,eu⟩ := predRepresented b e ve p pe
            refine ⟨.block u (n+1) .zero,⟨validGrow bc _ vu,by omega,fit,trivial,opow_pos _ omega0_pos⟩,?_⟩
            change prepend u.raw (n+1) .zero = _
            rw [eu]
            have eq : E0.predSuccRaw (.cons f s)=some p := er ▸ pe
            simp only [E0.rawFund,eq]
            -- Both definitions repeat the exact same exponent.
            exact prependRepeat p (n+1)
          | none =>
            obtain ⟨u,vu,eu⟩ := ie ve
            refine ⟨.block u 1 .zero,⟨vu,by omega,hc,trivial,opow_pos _ omega0_pos⟩,?_⟩
            have ep : E0.predSuccRaw (.cons f s)=none := er ▸ pe
            change RawE0.cons u.raw .zero = _
            rw [eu,er]
            simp only [E0.rawFund,ep]
      obtain ⟨v,vv,ev⟩ := singleton
      have small : v.ord<ω^e.ord := by
        unfold ord
        rw [ev]
        have good : (RawE0.cons e.raw .zero).isCNF=true := validRaw b e ve
        have lt := fundStrict (.cons e.raw .zero) good (by simp) n
        simpa [RawE0.value] using lt
      cases d with
      | zero => exact False.elim (Nat.not_lt_zero _ h.2.1)
      | succ d =>
        change ∃ u : BlockTerm, Valid c u ∧ u.raw=E0.rawFund n (prepend e.raw (d+1) .zero)
        rw [singletonFund]
        cases d with
        | zero => exact ⟨v,vv,ev⟩
        | succ d =>
          refine ⟨.block e (d+1) v,⟨ec,by omega,(Nat.lt_of_succ_lt h.2.2.1).trans_le bc,vv,small⟩,?_⟩
          rw [raw,ev]
    · obtain ⟨u,vu,eu⟩ := ir vr
      have nz := validRawNonzero r vr rz
      have small : u.ord<r.ord := by
        unfold ord
        rw [eu]
        exact fundStrict _ (validRaw b r vr) nz n
      refine ⟨.block e d u,⟨ec,h.2.1,h.2.2.1.trans_le bc,vu,small.trans h.2.2.2.2⟩,?_⟩
      change prepend e.raw d u.raw=E0.rawFund n (prepend e.raw d r.raw)
      rw [eu,prependFund e.raw r.raw nz]

/-- The Buchholz-Wainer fundamental step at current-base-minus-one is
below or equal to the actual next Goodstein marker. The comparison is
for the same raw syntax, actual next-base maximal predecessor. -/
theorem fundamentalBelowMove (n i : Nat) (positive : 0<run n i) :
    (E0.rawFund (n+1+i) (rawMarker n i)).value≤marker n (i+1) := by
  let b := n+2+i
  let c := b+1
  let t := readout b (run n i)
  have hb : 1<b := by dsimp [b]; omega
  have valid := (readoutCorrect b hb (run n i)).1
  obtain ⟨u,vu,eu⟩ := fundRepresented b c (n+1+i) (Nat.le_succ _) (by dsimp [c,b]; omega) t valid
  have nz : t ≠ .zero := by
    intro eq
    have ev := (readoutCorrect b hb (run n i)).2
    change t.eval b=run n i at ev
    rw [eq,eval] at ev
    omega
  have lt : u.ord<marker n i := by
    change u.raw.value<t.raw.value
    rw [eu]
    exact fundStrict _ (validRaw b t valid) (validRawNonzero t valid nz) _
  have up := maximalMove n i u vu lt
  change u.raw.value≤_ at up
  rw [eu] at up
  exact up

#print axioms predRepresented
#print axioms fundRepresented
#print axioms fundamentalBelowMove
end OrdinalProperties.Goodstein
