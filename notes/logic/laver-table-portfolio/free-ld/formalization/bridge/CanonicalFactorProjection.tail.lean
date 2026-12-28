namespace LaverTools.FiniteLD.Doubling

theorem finiteRightPower_adjacent (n i : Nat) :
    natColumn (canonicalRank n) (finiteRightPower (n+1) i).val=finiteRightPower n i := by
  induction i with
  | zero => exact adjacent_residue_column (canonicalRank n) 1
  | succ i ih =>
    apply Fin.ext
    change (canonical (n+1) (residueColumn _ 1) (finiteRightPower (n+1) i)).val %
      (canonicalRank n+1)=_
    have hc : natColumn (canonicalRank n) (residueColumn (canonicalRank (n+1)) 1).val=residueColumn (canonicalRank n) 1 := adjacent_residue_column (canonicalRank n) 1
    rw [canonical_adjacent,ih,hc]
    rfl

theorem canonical_period_proper {n s : Nat} {a : Rank (canonicalRank n)}
    (P : ExactRowPeriod (canonical n) a (2^s)) (ha : a.val<canonicalRank n) : s<n := by
  obtain ⟨m,hm,⟨S⟩⟩ := actual_image (canonical_laws n) a ha
  have Q : ExactRowPeriod (canonical n) a (m+1) := by
    refine ⟨Nat.zero_lt_succ _,S.width_dvd,S.phase_top (canonical_laws n) ha,?_⟩
    intro k l
    rw [← S.orbit k,← S.orbit l]
    exact ⟨fun eq => congrArg Fin.val (S.inj eq),fun eq => congrArg S.emb (Fin.ext eq)⟩
  have heq := first_top_unique (f:=fun k => (canonical n a (natColumn _ k)).val)
    P.pos Q.pos P.first_top Q.first_top
  by_cases h : n≤s
  · have hpow := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) h
    rw [← canonical_size n,heq] at hpow
    omega
  · omega

/-- The finite right chain stops by index n at width 2^n, without LT. -/
theorem finiteRightPower_stops_unconditional (n : Nat) :
    finiteRightPower n n=top (canonicalRank n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let a := residueColumn (canonicalRank (n+1)) 1
    let b := finiteRightPower (n+1) n
    have hproj : natColumn (canonicalRank n) b.val=top (canonicalRank n) := by
      exact (finiteRightPower_adjacent n n).trans ih
    have hb : (cycle b).val % 2^n=0 := by
      rw [← finite_residue_adjacent n b,hproj]
      simp [cycle,top,first]
    obtain ⟨s,_,P⟩ := canonical_exact_period (n+1) a
    have ha : a.val<canonicalRank (n+1) := by
      have he : a=first (canonicalRank (n+1)) := residueColumn_one _
      rw [he]
      have hp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 1≤n+1)
      have hs := canonical_size (n+1)
      simp [first]
      omega
    have hs := canonical_period_proper P ha
    have hd := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show s≤n by omega)) (Nat.dvd_iff_mod_eq_zero.mpr hb)
    have hz := (P.residue_zero (cycle b).val).mpr (Nat.dvd_iff_mod_eq_zero.mp hd)
    unfold residueRow at hz
    rw [residueColumn_cycle,cycle_val_zero_iff] at hz
    exact Fin.ext hz

theorem finiteFactorFold_adjacent (n i : Nat) (skipFirst : Bool) :
    natColumn (canonicalRank n) (finiteFactorFold (n+1) skipFirst i).val =
      finiteFactorFold n skipFirst i := by
  induction i with
  | zero =>
    apply Fin.ext
    change (2*(canonicalRank n+1)-1)%(canonicalRank n+1)=canonicalRank n
    have hp := pred_mod_of_dvd (q:=canonicalRank n+1) (M:=2*(canonicalRank n+1))
      (by omega) (show canonicalRank n+1 ∣ 2*(canonicalRank n+1) from ⟨2,Nat.mul_comm _ _⟩)
    simpa using hp
  | succ i ih =>
    change natColumn (canonicalRank n)
      (rankComp (canonical (n+1)) (finiteFactorFold (n+1) skipFirst i)
        (if skipFirst && i==0 then top (canonicalRank (n+1)) else finiteRightPower (n+1) i)).val=
      rankComp (canonical n) (finiteFactorFold n skipFirst i)
        (if skipFirst && i==0 then top (canonicalRank n) else finiteRightPower n i)
    rw [finite_rankComp_adjacent,ih]
    split
    · have hh : natColumn (canonicalRank n) (top (canonicalRank (n+1))).val=top (canonicalRank n) :=
        CoherentRows.one.adjacent n
      rw [hh]
    · rw [finiteRightPower_adjacent]

theorem finiteFactorFold_last (n : Nat) (skipFirst : Bool) :
    finiteFactorFold n skipFirst (n+1)=finiteFactorFold n skipFirst n := by
  change rankComp (canonical n) (finiteFactorFold n skipFirst n)
    (if skipFirst && n==0 then top (canonicalRank n) else finiteRightPower n n)=_
  rw [finiteRightPower_stops_unconditional,ite_self,rankComp_one_right (canonical_laws n)]

theorem finiteK_adjacent (n : Nat) :
    natColumn (canonicalRank n) (finiteK (n+1)).val=finiteK n := by
  unfold finiteK
  rw [finiteFactorFold_adjacent,finiteFactorFold_last]

theorem finiteQ_adjacent (n : Nat) :
    natColumn (canonicalRank n) (finiteQ (n+1)).val=finiteQ n := by
  unfold finiteQ
  rw [finiteFactorFold_adjacent,finiteFactorFold_last]

theorem finiteP_adjacent (n : Nat) :
    natColumn (canonicalRank n) (finiteP (n+1)).val=finiteP n := by
  apply Fin.ext
  unfold finiteP
  change (canonical (n+1) (finiteK (n+1)) (finiteK (n+1))).val%(canonicalRank n+1)=_
  rw [canonical_adjacent,finiteK_adjacent]

/-- The actual fixed finite generators (and every mixed expression) project
    without using LT. -/
theorem finite_factor_eval_adjacent (n : Nat) (e : FactorExpr) :
    natColumn (canonicalRank n) ((finiteFactorModel (n+1)).eval e).val=(finiteFactorModel n).eval e := by
  induction e with
  | P => exact finiteP_adjacent n
  | Q => exact finiteQ_adjacent n
  | I => exact CoherentRows.one.adjacent n
  | app a b ia ib =>
    apply Fin.ext
    change (canonical (n+1) ((finiteFactorModel (n+1)).eval a)
      ((finiteFactorModel (n+1)).eval b)).val % (canonicalRank n+1)=_
    rw [canonical_adjacent,ia,ib]
    rfl
  | comp a b ia ib =>
    change natColumn (canonicalRank n) (rankComp (canonical (n+1))
      ((finiteFactorModel (n+1)).eval a) ((finiteFactorModel (n+1)).eval b)).val=
      rankComp (canonical n) ((finiteFactorModel n).eval a) ((finiteFactorModel n).eval b)
    rw [finite_rankComp_adjacent,ia,ib]

def finiteFactorRows (e : FactorExpr) : CoherentRows where
  a := fun n => (finiteFactorModel n).eval e
  adjacent := fun n => finite_factor_eval_adjacent n e

theorem finite_factor_eval_rank_two (e : FactorExpr) :
    (finiteFactorModel 2).eval e=colorRankTwo (colorModel.eval e) := by
  induction e with
  | P => rfl
  | Q => rfl
  | I => rfl
  | app a b ia ib =>
    change canonical 2 ((finiteFactorModel 2).eval a) ((finiteFactorModel 2).eval b)=
      colorRankTwo ((colorModel.eval a).app (colorModel.eval b))
    rw [ia,ib,colorRankTwo_app]
  | comp a b ia ib =>
    change rankComp (canonical 2) ((finiteFactorModel 2).eval a) ((finiteFactorModel 2).eval b)=
      colorRankTwo ((colorModel.eval a).comp (colorModel.eval b))
    rw [ia,ib,colorRankTwo_comp]

theorem finite_factor_residue_color_unconditional (n : Nat) (hn : 2≤n) (e : FactorExpr) :
    (cycle ((finiteFactorModel n).eval e)).val%4=(cycle (colorRankTwo (colorModel.eval e))).val := by
  have hh := (finiteFactorRows e).value_coherent 2 n hn
  change (cycle ((finiteFactorModel n).eval e)).val%4=(cycle ((finiteFactorModel 2).eval e)).val at hh
  rwa [finite_factor_eval_rank_two] at hh

#print axioms finiteRightPower_stops_unconditional
#print axioms finite_factor_eval_adjacent
#print axioms finite_factor_residue_color_unconditional
end LaverTools.FiniteLD.Doubling
