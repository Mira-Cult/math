import OrdinalAnalysisAdaptersGoodsteinMathlib436.Termination

/-! Exact initial tower and its uniform bound in the published PA
notation.  This is the ordinary ordinal bound on the literal run, not
a proof of the Hardy lower growth comparison inside a source theory. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BlockTerm
open _root_.Ordinal
open scoped _root_.Ordinal

def termTower : Nat→BlockTerm
  | 0 => .block .zero 1 .zero
  | n+1 => .block (termTower n) 1 .zero

theorem termTowerEval (b n : Nat) : (termTower n).eval b=tower b n := by
  induction n with
  | zero => simp [termTower,eval,tower]
  | succ n ih => simp [termTower,eval,ih,tower]

theorem termTowerValid (b : Nat) (hb : 1<b) (n : Nat) : Valid b (termTower n) := by
  induction n with
  | zero => exact ⟨trivial,by omega,hb,trivial,opow_pos _ omega0_pos⟩
  | succ n ih => exact ⟨ih,by omega,hb,trivial,opow_pos _ omega0_pos⟩

theorem termTowerValue (n : Nat) : (termTower n).ord=(fun o : Ordinal.{0} => ω^o)^[n] 1 := by
  induction n with
  | zero => simp [termTower,ord_block]
  | succ n ih => simp [termTower,ord_block,ih,Function.iterate_succ_apply']

theorem termTowerStrict (n : Nat) : (termTower n).ord < (termTower (n+1)).ord := by
  induction n with
  | zero => simp [termTower,ord_block,one_lt_omega0]
  | succ n ih =>
    simp only [termTower,ord_block,Nat.cast_one,mul_one,ord_zero,add_zero] at *
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr ih

theorem initialMarker (n : Nat) : marker n 0 = (termTower (n+1)).ord := by
  let b := n+2
  have hb : 1<b := by dsimp [b]; omega
  have read := readoutCorrect b hb (tower b (n+1))
  apply (exactComparison hb _ _ read.1 (termTowerValid b hb (n+1))).2.mp
  rw [read.2,termTowerEval]

theorem freezeZero (n i : Nat) (z : run n i=0) : run n (i+1)=0 := by
  unfold run
  rw [z]
  exact moveZero n i

theorem markerAtZero (n i : Nat) (z : run n i=0) : marker n i=0 := by
  unfold marker
  rw [z]
  rfl

theorem markerBound (n i : Nat) : marker n i < (termTower (n+2)).ord := by
  induction i with
  | zero => rw [initialMarker]; exact termTowerStrict (n+1)
  | succ i ih =>
    by_cases z : run n i=0
    · have h := freezeZero n i z
      have pos : 0<(termTower (n+2)).ord := by
        exact ordPos _ _ 1 (termTowerValid 2 (by omega) (n+2))
      exact (markerAtZero n (i+1) h).symm ▸ pos
    · exact (strictStep n i (Nat.pos_of_ne_zero z)).trans ih

#print axioms initialMarker
#print axioms markerBound
end OrdinalProperties.Goodstein
