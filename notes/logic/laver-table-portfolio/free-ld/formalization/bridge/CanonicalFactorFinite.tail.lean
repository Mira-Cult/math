namespace LaverTools.FiniteLD.Doubling

/-- The finite right chain starts at the residue-one generator. -/
def finiteRightPower (n : Nat) : Nat→Rank (canonicalRank n)
  | 0 => residueColumn (canonicalRank n) 1
  | i+1 => canonical n (residueColumn (canonicalRank n) 1) (finiteRightPower n i)

theorem rightPower_projects (h : LT) (n i : Nat) :
    (rightPower h i).val.a n=finiteRightPower n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change canonical n (residueColumn _ 1) ((rightPower h i).val.a n)=_
    rw [ih]; rfl

theorem finiteRightPower_stops (h : LT) (n : Nat) :
    finiteRightPower n n=top (canonicalRank n) := by
  rw [← rightPower_projects h n n]
  have hc := rightPower_critical h n
  have hh := (canonicalGoodAlgebra.tr_high (rightPower h n) hc.1 n
    (by change n≤(rightPower h n).cr; rw [hc.2]; exact kappa_cofinal h n))
  exact hh

theorem finiteRightPower_zero_persists (n i : Nat)
    (h : finiteRightPower n i=top (canonicalRank n)) :
    finiteRightPower n (i+1)=top (canonicalRank n) := by
  change canonical n (residueColumn _ 1) (finiteRightPower n i)=_
  rw [h,rank_right_top (canonical_laws n)]

/-- Fixed finite chain product; after the first top/zero the remaining
    factors are top and do not alter the product. 'skipFirst' omits index 0. -/
def finiteFactorFold (n : Nat) (skipFirst : Bool) : Nat→Rank (canonicalRank n)
  | 0 => top (canonicalRank n)
  | i+1 => rankComp (canonical n) (finiteFactorFold n skipFirst i)
      (if skipFirst && i==0 then top (canonicalRank n) else finiteRightPower n i)

def finiteK (n : Nat) : Rank (canonicalRank n) := finiteFactorFold n false n
def finiteQ (n : Nat) : Rank (canonicalRank n) := finiteFactorFold n true n
def finiteP (n : Nat) : Rank (canonicalRank n) := canonical n (finiteK n) (finiteK n)

/-- Executable stop-at-first-zero variant, checked equal to the fixed-cut
    fold at the given bounded fuel. -/
def finiteFactorStopped (n : Nat) (skipFirst : Bool) :
    Nat→Nat→Rank (canonicalRank n)→Rank (canonicalRank n)
  | 0,_,acc => acc
  | fuel+1,i,acc =>
      if finiteRightPower n i=top (canonicalRank n) then acc
      else finiteFactorStopped n skipFirst fuel (i+1)
        (rankComp (canonical n) acc
          (if skipFirst && i==0 then top (canonicalRank n) else finiteRightPower n i))

theorem finiteFold_stable_top (n : Nat) (skipFirst : Bool) (i : Nat)
    (hz : finiteRightPower n i=top (canonicalRank n)) :
    ∀ k, finiteFactorFold n skipFirst (i+k)=finiteFactorFold n skipFirst i := by
  have hzeroAll : ∀ j, finiteRightPower n (i+j)=top (canonicalRank n) := by
    intro j
    induction j with
    | zero => exact hz
    | succ j ih => exact finiteRightPower_zero_persists n (i+j) ih
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hzero := hzeroAll k
    change rankComp (canonical n) (finiteFactorFold n skipFirst (i+k))
      (if skipFirst && (i+k)==0 then top (canonicalRank n) else finiteRightPower n (i+k)) = _
    rw [hzero,ite_self,rankComp_one_right (canonical_laws n)]
    exact ih

theorem finiteStopped_correct (n : Nat) (skipFirst : Bool) (fuel i : Nat) :
    finiteFactorStopped n skipFirst fuel i (finiteFactorFold n skipFirst i)=finiteFactorFold n skipFirst (i+fuel) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    unfold finiteFactorStopped
    by_cases hz : finiteRightPower n i=top (canonicalRank n)
    · rw [if_pos hz]
      exact (finiteFold_stable_top n skipFirst i hz (fuel+1)).symm
    · rw [if_neg hz]
      change finiteFactorStopped n skipFirst fuel (i+1) (finiteFactorFold n skipFirst (i+1))=_
      rw [ih]
      congr 1
      omega

theorem finiteK_stopped (n : Nat) :
    finiteFactorStopped n false n 0 (top (canonicalRank n))=finiteK n :=
  by simpa only [finiteFactorFold,Nat.zero_add,finiteK] using finiteStopped_correct n false n 0

theorem finiteQ_stopped (n : Nat) :
    finiteFactorStopped n true n 0 (top (canonicalRank n))=finiteQ n :=
  by simpa only [finiteFactorFold,Nat.zero_add,finiteQ] using finiteStopped_correct n true n 0

theorem factorOdd_prefix_projects (h : LT) (n i : Nat) :
    (prefixProduct (blockFactors h (indexEx (factorEnum false))) i).val.a n=
      finiteFactorFold n false i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : blockFactors h (indexEx (factorEnum false)) i=rightPower h i := by
      unfold blockFactors
      rw [factorOdd_ex]
      exact (rightPower h i).comp_one
    change rankComp (canonical n)
      ((prefixProduct (blockFactors h (indexEx (factorEnum false))) i).val.a n)
      ((blockFactors h (indexEx (factorEnum false)) i).val.a n)=_
    rw [ih,he,rightPower_projects]
    rfl

theorem factorEven_prefix_projects (h : LT) (n i : Nat) :
    (prefixProduct (blockFactors h (indexEx (factorEnum true))) i).val.a n=
      finiteFactorFold n true i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change rankComp (canonical n)
      ((prefixProduct (blockFactors h (indexEx (factorEnum true))) i).val.a n)
      ((blockFactors h (indexEx (factorEnum true)) i).val.a n)=_
    rw [ih]
    have he : (blockFactors h (indexEx (factorEnum true)) i).val.a n=
        (if true && i==0 then top (canonicalRank n) else finiteRightPower n i) := by
      cases i with
      | zero => rfl
      | succ i =>
        have h' : blockFactors h (indexEx (factorEnum true)) (i+1)=rightPower h (i+1) := by
          unfold blockFactors
          rw [factorEven_ex,if_neg (by omega)]
          exact (rightPower h (i+1)).comp_one
        rw [h',rightPower_projects]
        rfl
    rw [he]
    rfl

theorem factorK_projects (h : LT) (n : Nat) : (factorK h).val.a n=finiteK n :=
  factorOdd_prefix_projects h n n

theorem factorQ_projects (h : LT) (n : Nat) : (factorQ h).val.a n=finiteQ n :=
  factorEven_prefix_projects h n n

theorem factorP_projects (h : LT) (n : Nat) : (factorP h).val.a n=finiteP n := by
  change canonical n ((factorK h).val.a n) ((factorK h).val.a n)=_
  rw [factorK_projects]
  rfl

def finiteFactorModel (n : Nat) : FactorModel (Rank (canonicalRank n)) where
  app := canonical n
  comp := rankComp (canonical n)
  one := top (canonicalRank n)
  gen := fun b => if b then finiteQ n else finiteP n
  comp_assoc := rankComp_assoc (canonical_laws n)
  comp_one := rankComp_one_right (canonical_laws n)
  one_comp := rankComp_one_left (canonical_laws n)
  one_app := fun a => top_row (canonical_laws n) a.val a.isLt
  app_one := rank_right_top (canonical_laws n)
  comp_app := rankComp_app (canonical_laws n)
  app_comp := rank_app_comp (canonical_laws n)

theorem factor_eval_projects (h : LT) (n : Nat) (e : FactorExpr) :
    ((actualFactorModel h).eval e).val.a n=(finiteFactorModel n).eval e := by
  induction e with
  | P => exact factorP_projects h n
  | Q => exact factorQ_projects h n
  | I => rfl
  | app a b ia ib =>
    change canonical n (((actualFactorModel h).eval a).val.a n) (((actualFactorModel h).eval b).val.a n)=
      canonical n ((finiteFactorModel n).eval a) ((finiteFactorModel n).eval b)
    rw [ia,ib]
  | comp a b ia ib =>
    change rankComp (canonical n) (((actualFactorModel h).eval a).val.a n) (((actualFactorModel h).eval b).val.a n)=
      rankComp (canonical n) ((finiteFactorModel n).eval a) ((finiteFactorModel n).eval b)
    rw [ia,ib]

/-- Actual finite definition of a high alignment witness, with residue highs
    interpreted exactly as congruence to 0 modulo 4. Independent of LT. -/
def FiniteFactorWitness (n : Nat) (e f : FactorExpr) : Prop :=
    (cycle ((finiteFactorModel n).eval e)).val%4=0 ∧
    (cycle ((finiteFactorModel n).eval f)).val%4=0 ∧
    (finiteFactorModel n).eval (.comp e .P)=(finiteFactorModel n).eval (.comp f .Q)

theorem finite_high_projects (h : LT) (n : Nat) (hn : 2≤n) (e : FactorExpr)
    (he : (cycle ((finiteFactorModel n).eval e)).val%4=0) :
    ((actualFactorModel h).eval e).val.value 2=0 := by
  have hco := ((actualFactorModel h).eval e).val.value_coherent 2 n hn
  change (((actualFactorModel h).eval e).val.value n)%4 =
    ((actualFactorModel h).eval e).val.value 2 at hco
  have hpr := factor_eval_projects h n e
  change (cycle (((actualFactorModel h).eval e).val.a n)).val%4=
    ((actualFactorModel h).eval e).val.value 2 at hco
  rw [hpr,he] at hco
  exact hco.symm

theorem goodRow_separating_cut {a b : GoodRow} (h : a≠b) :
    ∃ n, a.val.a n≠b.val.a n := by
  classical
  by_cases h' : ∃ n,a.val.a n≠b.val.a n
  · exact h'
  · exfalso
    apply h
    apply Subtype.ext
    apply CoherentRows.ext'
    intro n
    by_cases he : a.val.a n=b.val.a n
    · exact he
    · exact False.elim (h' ⟨n,he⟩)

/-- Each fixed syntax pair stops being a finite witness at some finite cut,
    and is excluded at all larger cuts. -/
theorem fixed_pair_eventually_excluded (h : LT) (e f : FactorExpr) :
    ∃ N, ∀ n, N≤n → ¬FiniteFactorWitness n e f := by
  let M := actualFactorModel h
  by_cases he : (M.eval e).val.value 2=0
  · by_cases hf : (M.eval f).val.value 2=0
    · have hab := canonical_alignment_impossible h e f he hf
      obtain ⟨c,hc⟩ := goodRow_separating_cut hab
      refine ⟨max 2 c,?_⟩
      intro n hn hw
      have hpeq := hw.2.2
      rw [← factor_eval_projects h n (.comp e .P),
        ← factor_eval_projects h n (.comp f .Q)] at hpeq
      exact hc (((M.eval (.comp e .P)).val).rows_down (M.eval (.comp f .Q)).val n hpeq c (by omega))
    · exact ⟨2,fun n hn hw => hf (finite_high_projects h n hn f hw.2.1)⟩
  · exact ⟨2,fun n hn hw => he (finite_high_projects h n hn e hw.1)⟩

#print axioms finiteK_stopped
#print axioms factor_eval_projects
#print axioms fixed_pair_eventually_excluded
end LaverTools.FiniteLD.Doubling
