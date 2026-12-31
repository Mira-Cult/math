import OrdinalAnalysisAdaptersGoodsteinMathlib436.CNF

/-! Exact descent and termination for the literal bounded Goodstein run.
The decreasing marker is the ordinary ordinal denotation of the
published PA CNF readout; no alternate numerical clock is substituted. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BlockTerm
open _root_.Ordinal
open scoped _root_.Ordinal

theorem changedPositive (b c n : Nat) (hb : 1<b) (bc : b≤c) (pos : 0<n) :
    0<baseChange (b,c) n := by
  rw [←readoutHigher]
  have corr := readoutCorrect b hb n
  generalize hh : readout b n=t at *
  cases t with
  | zero => simp [eval] at corr; omega
  | block e d r => exact evalPos (hb.trans_le bc) e r d (validGrow bc _ corr.1)

noncomputable def marker (n i : Nat) : Ordinal.{0} :=
  (readout (n+2+i) (run n i)).ord

theorem markerBelowEpsilon (n i : Nat) : marker n i<ε₀ :=
  BeeperPA.Ordinal.RawE0.value_lt_epsilon _

theorem strictStep (n i : Nat) (positive : 0<run n i) : marker n (i+1)<marker n i := by
  let b := n+2+i
  let c := b+1
  let m := run n i
  have hb : 1<b := by dsimp [b]; omega
  have bc : b≤c := Nat.le_succ _
  have hc : 1<c := hb.trans_le bc
  have changed := changedPositive b c m hb bc positive
  have lt : baseChange (b,c) m-1<baseChange (b,c) m := by omega
  have one := readoutCorrect c hc (baseChange (b,c) m-1)
  have two := readoutCorrect c hc (baseChange (b,c) m)
  have strict : (readout c (baseChange (b,c) m-1)).ord < (readout c (baseChange (b,c) m)).ord :=
    (exactComparison hc _ _ one.1 two.1).1.mp (by rw [one.2,two.2]; exact lt)
  rw [←preservation b c m hb bc] at strict
  change (readout c (baseChange (b,c) m-1)).ord < (readout b m).ord
  exact strict

/-- The executable raw notation is the actual published comparison,
not merely an ordinary ordinal majorant. -/
def rawMarker (n i : Nat) : BeeperPA.Ordinal.RawE0 :=
  (readout (n+2+i) (run n i)).raw

theorem rawMarkerCNF (n i : Nat) : (rawMarker n i).isCNF=true :=
  readoutCNF _ _ (by omega)

theorem strictRawStep (n i : Nat) (positive : 0<run n i) :
    (rawMarker n (i+1)).ltb (rawMarker n i)=true :=
  (BeeperPA.Ordinal.RawE0.compare_cnf _ _ (rawMarkerCNF n (i+1)) (rawMarkerCNF n i)).mpr
    (strictStep n i positive)

/-- At a positive move the actual numerical predecessor is maximal
among all block CNF expressions admitted at the new base and lying
strictly below the previous marker. This is not a separately chosen
fundamental sequence. -/
theorem maximalMove (n i : Nat) (t : BlockTerm)
    (valid : Valid (n+2+i+1) t) (lt : t.ord<marker n i) :
    t.ord≤marker n (i+1) := by
  let b := n+2+i
  let c := b+1
  let m := run n i
  have hb : 1<b := by dsimp [b]; omega
  have hc : 1<c := by dsimp [c,b]; omega
  have v := readoutCorrect c hc (baseChange (b,c) m)
  have old : (readout c (baseChange (b,c) m)).ord=marker n i :=
    (preservation b c m hb (Nat.le_succ _)).symm
  have below : t.eval c < baseChange (b,c) m := by
    rw [←v.2]
    exact (exactComparison hc _ _ valid v.1).1.mpr (old.symm ▸ lt)
  have newer := readoutCorrect c hc (baseChange (b,c) m-1)
  have num : t.eval c≤(readout c (baseChange (b,c) m-1)).eval c := by rw [newer.2]; omega
  change t.ord ≤ (readout c (baseChange (b,c) m-1)).ord
  rcases lt_or_eq_of_le num with strict|equal
  · exact ((exactComparison hc _ _ valid newer.1).1.mp strict).le
  · exact ((exactComparison hc _ _ valid newer.1).2.mp equal).le

theorem terminates (n : Nat) : ∃ i, run n i=0 := by
  by_contra h
  push Not at h
  have impossible (a : Ordinal.{0}) (ac : Acc (·<·) a) : ∀ i, marker n i=a → False := by
    induction ac with
    | intro a _ ih =>
      intro i hi
      have descent : marker n (i+1)<a := hi ▸ strictStep n i (Nat.pos_of_ne_zero (h i))
      exact ih _ descent (i+1) rfl
  exact impossible (marker n 0) (wellFounded_lt.apply _) 0 rfl

theorem uniqueFirstZero (n : Nat) : ∃! i, firstHit n i=true := by
  obtain ⟨i,hi,minimal⟩ := Nat.findX (terminates n)
  refine ⟨i,(firstHitExact n i).mpr ⟨hi,minimal⟩,?_⟩
  intro j hj
  obtain ⟨z,prior⟩ := (firstHitExact n j).mp hj
  rcases Nat.lt_trichotomy j i with lt|eq|gt
  · exact False.elim (minimal j lt z)
  · exact eq
  · exact False.elim (prior i gt hi)

#print axioms markerBelowEpsilon
#print axioms strictStep
#print axioms strictRawStep
#print axioms maximalMove
#print axioms terminates
#print axioms uniqueFirstZero
end OrdinalProperties.Goodstein
