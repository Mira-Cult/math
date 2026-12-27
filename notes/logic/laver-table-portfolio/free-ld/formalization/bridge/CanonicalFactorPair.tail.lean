namespace LaverTools.FiniteLD.Doubling

def factorEnum (b : Bool) (i : Nat) : Nat := 2*i+(if b then 0 else 1)

theorem factorEnum_strict (b : Bool) (i j : Nat) (h : i<j) :
    factorEnum b i<factorEnum b j := by
  unfold factorEnum
  omega

theorem factorEnum_pos (b : Bool) : ∃ i, 0<indexEx (factorEnum b) i := by
  cases b
  · exact ⟨0,by decide⟩
  · exact ⟨1,by decide⟩

theorem factorEnum_disjoint (b c : Bool) (h : b≠c) :
    ∃ N, ∀ k, N≤k → (∃ i, factorEnum b i=k) → (∃ j, factorEnum c j=k) → False := by
  refine ⟨0,?_⟩
  rintro k _ ⟨i,hi⟩ ⟨j,hj⟩
  cases b <;> cases c <;> simp [factorEnum] at hi hj h <;> omega

theorem factorOdd_ex (i : Nat) : indexEx (factorEnum false) i=1 := by
  cases i with
  | zero => rfl
  | succ i => change (2*(i+1)+1)-(2*i+1)-1=1; omega

theorem factorEven_ex (i : Nat) : indexEx (factorEnum true) i=(if i=0 then 0 else 1) := by
  cases i with
  | zero => rfl
  | succ i =>
    have h : i+1≠0 := by omega
    rw [if_neg h]
    change (2*(i+1)+0)-(2*i+0)-1=1
    omega

def factorK (h : LT) : GoodRow := blockGenerator h (indexEx (factorEnum false))
def factorQ (h : LT) : GoodRow := blockGenerator h (indexEx (factorEnum true))
def factorP (h : LT) : GoodRow := (factorK h).app (factorK h)

/-- The exact canonical pair from the high-factor definition: P=k*k, Q=q.
    The sequence ex for k is all ones, and for q omits only its first block. -/
def factorG (h : LT) (b : Bool) : GoodRow := if b then factorQ h else factorP h

theorem factorK_nonidentity (h : LT) : factorK h≠GoodRow.one :=
  blockGenerator_nonidentity h (indexEx (factorEnum false)) 0 (by decide)

theorem factorQ_nonidentity (h : LT) : factorQ h≠GoodRow.one :=
  blockGenerator_nonidentity h (indexEx (factorEnum true)) 1 (by decide)

theorem factorP_nonidentity (h : LT) : factorP h≠GoodRow.one :=
  (canonicalGoodAlgebra.critical_app (factorK h) (factorK h) (factorK_nonidentity h)).1

theorem factorG_nonidentity (h : LT) (b : Bool) : factorG h b≠GoodRow.one := by
  cases b
  · exact factorP_nonidentity h
  · exact factorQ_nonidentity h

theorem factorP_reachable (h : LT) (a : GoodRow) :
    RightReach (a.app (factorK h)) (a.app (factorP h)) := by
  have hld := canonicalGoodAlgebra.ld a (factorK h) (factorK h)
  change a.app (factorP h)=(a.app (factorK h)).app (a.app (factorK h)) at hld
  rw [hld]
  exact (RightReach.refl _).snoc
    (canonicalGoodAlgebra.critical_app a (factorK h) (factorK_nonidentity h)).1

theorem factorG_reach_base (h : LT) (a : GoodRow) (b : Bool) :
    RightReach (a.app (enumeratedGenerators h factorEnum b)) (a.app (factorG h b)) := by
  cases b
  · exact factorP_reachable h a
  · exact RightReach.refl _

theorem factorG_separated (h : LT) : SeparatedFamily (factorG h) := by
  have hsep := enumeratedGenerators_separated h factorEnum factorEnum_strict factorEnum_pos factorEnum_disjoint
  intro i j hij a u v hu hv
  exact hsep i j hij a u v ((factorG_reach_base h a i).trans hu)
    ((factorG_reach_base h a j).trans hv)

theorem factorG_free (h : LT) (u v : C1ColoredComparison.ColoredTree Bool) :
    u.eval GoodRow.app (factorG h)=v.eval GoodRow.app (factorG h) ↔
      ∃ w,C1ColoredComparison.ColoredTree.Fwd u w ∧ C1ColoredComparison.ColoredTree.Fwd v w :=
  separated_family_free (factorG_nonidentity h) (factorG_separated h) u v

/-- Low finite projections, computed by the actual canonical table function.
    Rank 1 in width four is residue 2. -/
theorem factorK_rank_two (h : LT) : (factorK h).val.a 2 = ⟨0,by decide⟩ := by
  rfl

theorem factorQ_rank_two (h : LT) : (factorQ h).val.a 2 = ⟨1,by decide⟩ := by
  rfl

theorem factorP_rank_two (h : LT) : (factorP h).val.a 2 = ⟨1,by decide⟩ := by
  rfl

#print axioms factorG_free
#print axioms factorP_rank_two
#print axioms factorQ_rank_two
end LaverTools.FiniteLD.Doubling
