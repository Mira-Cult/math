namespace LaverTools.FiniteLD.Doubling

theorem goodRow_one_action (x : Nat) : GoodRow.one.J x=x := by
  have h : LaverGap.Crossing CoherentRows.one.periodTrace x x := by
    change CoherentRows.one.periodExponent x≤x ∧ x<CoherentRows.one.periodExponent (x+1)
    rw [CoherentRows.period_top _ x rfl,CoherentRows.period_top _ (x+1) rfl]
    omega
  exact LaverGap.crossing_unique CoherentRows.one.periodTrace
    (CoherentRows.one.action_cross CoherentRows.good_one x) h

theorem goodRow_comp_action (a b : GoodRow) (x : Nat) :
    (a.comp b).J x=a.J (b.J x) :=
  canonicalGoodAlgebra.comp_action a b x

def compPower (a : GoodRow) : Nat → GoodRow
  | 0 => GoodRow.one
  | n+1 => a.comp (compPower a n)

theorem compPower_fixes (a : GoodRow) (x n : Nat) (h : a.J x=x) :
    (compPower a n).J x=x := by
  induction n with
  | zero => exact goodRow_one_action x
  | succ n ih =>
    change (a.comp (compPower a n)).J x=x
    rw [goodRow_comp_action,ih,h]

theorem compPower_trace (a : GoodRow) (e n : Nat) (h : GoodRow.tr e a GoodRow.one) :
    GoodRow.tr e (compPower a n) GoodRow.one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := GoodRow.tr_comp e h ih
    rw [GoodRow.one.comp_one] at hh
    exact hh

theorem compPower_moves_orbit (h : LT) (i j n : Nat) (hij : i≤j) :
    (compPower (rightPower h i) n).J (kappa h j)=kappa h (j+n) := by
  induction n with
  | zero => exact goodRow_one_action _
  | succ n ih =>
    change ((rightPower h i).comp (compPower (rightPower h i) n)).J (kappa h j)=_
    rw [goodRow_comp_action,ih,rightPower_moves h i (j+n) (by omega)]
    rfl

/-- One block per critical index, with any finite multiplicity. -/
def blockFactors (h : LT) (ex : Nat → Nat) (i : Nat) : GoodRow :=
  compPower (rightPower h i) (ex i)

theorem blockFactors_fix_before (h : LT) (ex : Nat → Nat) (i x : Nat)
    (hx : x<kappa h i) : (blockFactors h ex i).J x=x := by
  apply compPower_fixes
  have hc := rightPower_critical h i
  apply canonicalGoodAlgebra.fixes (rightPower h i) hc.1
  change x<(rightPower h i).cr
  rwa [hc.2]

theorem blockFactors_late (h : LT) (ex : Nat → Nat) : LateFactors (blockFactors h ex) := by
  constructor
  · intro e i he
    apply compPower_trace
    have hc := rightPower_critical h i
    apply canonicalGoodAlgebra.tr_high (rightPower h i) hc.1
    change e≤(rightPower h i).cr
    rw [hc.2]
    exact Nat.le_trans he (kappa_cofinal h i)
  · intro x i hx
    exact blockFactors_fix_before h ex i x (Nat.lt_of_lt_of_le hx (kappa_cofinal h i))

def blockCount (ex : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => blockCount ex n+ex n

theorem block_prefix_moves (h : LT) (ex : Nat → Nat) (i j : Nat) (hij : i≤j+1) :
    (prefixProduct (blockFactors h ex) i).J (kappa h j)=kappa h (j+blockCount ex i) := by
  induction i generalizing j with
  | zero => exact goodRow_one_action _
  | succ i ih =>
    change ((prefixProduct (blockFactors h ex) i).comp (blockFactors h ex i)).J (kappa h j)=_
    rw [goodRow_comp_action, show (blockFactors h ex i).J (kappa h j)=kappa h (j+ex i)
      from compPower_moves_orbit h i j (ex i) (by omega),
      ih (j+ex i) (by omega)]
    congr 1
    simp only [blockCount]
    omega

theorem prefix_fixes_all (F : Nat → GoodRow) (x n : Nat)
    (hf : ∀ i, (F i).J x=x) : (prefixProduct F n).J x=x := by
  induction n with
  | zero => exact goodRow_one_action _
  | succ n ih =>
    change ((prefixProduct F n).comp (F n)).J x=x
    rw [goodRow_comp_action,hf n,ih]

theorem infinite_fixes_all (F : Nat → GoodRow) (H : LateFactors F) (x : Nat)
    (hf : ∀ i, (F i).J x=x) : (infiniteProduct F H).J x=x := by
  rw [infiniteProduct_action]
  exact prefix_fixes_all F x _ hf

def blockTail (h : LT) (ex : Nat → Nat) (i : Nat) : GoodRow :=
  infiniteProduct (shiftFactors (blockFactors h ex) i)
    (shift_late (blockFactors h ex) (blockFactors_late h ex) i)

theorem blockTail_fix_before (h : LT) (ex : Nat → Nat) (i x : Nat)
    (hx : x<kappa h i) : (blockTail h ex i).J x=x := by
  apply infinite_fixes_all
  intro j
  change (blockFactors h ex (i+j)).J x=x
  apply blockFactors_fix_before
  by_cases he : j=0
  · simpa [he] using hx
  · exact Nat.lt_trans hx (kappa_strict h (by omega))

theorem blockTail_split (h : LT) (ex : Nat → Nat) (i : Nat) :
    blockTail h ex i=(blockFactors h ex i).comp (blockTail h ex (i+1)) := by
  have hh := infiniteProduct_split (shiftFactors (blockFactors h ex) i)
    (shift_late (blockFactors h ex) (blockFactors_late h ex) i) 1
  change blockTail h ex i=(GoodRow.one.comp (blockFactors h ex i)).comp _ at hh
  rw [GoodRow.one_comp] at hh
  -- Shift composition by one; proof arguments do not affect the result.
  have he : shiftFactors (shiftFactors (blockFactors h ex) i) 1 =
      shiftFactors (blockFactors h ex) (i+1) := by
    funext j
    simp only [shiftFactors]
    congr 1
    omega
  simpa only [blockTail,he] using hh

theorem blockTail_moves_at (h : LT) (ex : Nat → Nat) (i : Nat) :
    (blockTail h ex i).J (kappa h i)=kappa h (i+ex i) := by
  rw [blockTail_split,goodRow_comp_action,
    blockTail_fix_before h ex (i+1) (kappa h i) (kappa_step h i)]
  exact compPower_moves_orbit h i i (ex i) (Nat.le_refl _)

theorem blockTail_critical (h : LT) (ex : Nat → Nat) (i : Nat) (he : 0<ex i) :
    blockTail h ex i≠GoodRow.one ∧ (blockTail h ex i).cr=kappa h i := by
  let T := blockTail h ex i
  have hm := blockTail_moves_at h ex i
  have hmove : kappa h i<T.J (kappa h i) := by
    change kappa h i<(blockTail h ex i).J (kappa h i)
    rw [hm]
    exact kappa_strict h (by omega)
  have hne : T≠GoodRow.one := by
    intro h'
    rw [h',goodRow_one_action] at hmove
    omega
  refine ⟨hne,?_⟩
  change T.cr=kappa h i
  by_cases hl : T.cr<kappa h i
  · have hf := blockTail_fix_before h ex i T.cr hl
    have hm := canonicalGoodAlgebra.moves T hne T.cr (Nat.le_refl _)
    change T.cr<T.J T.cr at hm
    change T.J T.cr=T.cr at hf
    omega
  · by_cases hh : kappa h i<T.cr
    · have hf := canonicalGoodAlgebra.fixes T hne (kappa h i) hh
      change T.J (kappa h i)=kappa h i at hf
      omega
    · omega

def blockGenerator (h : LT) (ex : Nat → Nat) : GoodRow :=
  infiniteProduct (blockFactors h ex) (blockFactors_late h ex)

theorem blockGenerator_split (h : LT) (ex : Nat → Nat) (i : Nat) :
    blockGenerator h ex=(prefixProduct (blockFactors h ex) i).comp (blockTail h ex i) :=
  infiniteProduct_split (blockFactors h ex) (blockFactors_late h ex) i

/-- General untransported single-block gap: exact endpoints of the gap for
    the actual coherent generator with arbitrary block multiplicities. -/
theorem blockGenerator_gap_data (h : LT) (ex : Nat → Nat) (i : Nat) (he : 0<ex i) :
    let l := prefixProduct (blockFactors h ex) i
    let t := blockTail h ex i
    t≠GoodRow.one ∧ t.cr=kappa h i ∧
      l.J t.cr=kappa h (i+blockCount ex i) ∧
      l.J (t.J t.cr)=kappa h (i+blockCount ex i+ex i) := by
  dsimp only
  have hc := blockTail_critical h ex i he
  refine ⟨hc.1,hc.2,?_,?_⟩
  · rw [hc.2,block_prefix_moves h ex i i (by omega)]
  · rw [hc.2,blockTail_moves_at,block_prefix_moves h ex i (i+ex i) (by omega)]
    congr 1
    omega

#print axioms blockGenerator_gap_data
#print axioms blockTail_critical
end LaverTools.FiniteLD.Doubling
