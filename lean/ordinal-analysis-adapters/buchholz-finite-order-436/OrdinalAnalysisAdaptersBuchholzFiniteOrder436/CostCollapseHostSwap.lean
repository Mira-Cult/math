import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostCollapseHostArguments
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyFlat
open StructuralTrace (Tag)
open FiniteTrace.OperatorCertificate StructuralMajorant

def flip : Ordering→Ordering
  | .lt=>.gt
  | .eq=>.eq
  | .gt=>.lt

theorem flipNat (a b : Nat) : flip (Ord.compare a b)=Ord.compare b a := by
  rcases Nat.lt_trichotomy a b with h|rfl|h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_gt.mpr h];rfl
  · simp [flip]
  · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_lt.mpr h];rfl

theorem flipNatCmp (a b : Nat) : flip (StagedBH.natCmp a b)=StagedBH.natCmp b a := by
  rcases Nat.lt_trichotomy a b with h|rfl|h
  · rw [StagedBH.natCmp_lt h,StagedBH.natCmp_gt h];rfl
  · simp [flip]
  · rw [StagedBH.natCmp_gt h,StagedBH.natCmp_lt h];rfl

theorem flipTokens (a b : List Nat) : flip (pathCmp a b)=pathCmp b a := by
  induction a generalizing b with
  | nil=>cases b <;> rfl
  | cons x a ih=>
    cases b with
    | nil=>rfl
    | cons y b=>
      simp only [pathCmp]
      rw [←flipNat x y]
      cases e:Ord.compare x y <;> simp [e,flip]
      exact ih b

theorem flipList {cross back : Nat→Nat→Ordering} (hs : ∀ i j,flip (cross i j)=back j i)
    (l k : List Nat) : flip (StructuralTrace.listCmp cross l k)=StructuralTrace.listCmp back k l := by
  induction l generalizing k with
  | nil=>cases k <;> rfl
  | cons a l ih=>
    cases k with
    | nil=>rfl
    | cons b k=>
      simp only [StructuralTrace.listCmp]
      rw [←hs a b]
      cases h:cross a b <;> simp [h,flip]
      exact ih k

theorem flipTag {cross back : Nat→Nat→Ordering} (hs : ∀ i j,flip (cross i j)=back j i)
    (a b : Tag) : flip (StructuralTrace.tagCmp cross a b)=StructuralTrace.tagCmp back b a := by
  cases a <;> cases b <;> try rfl
  · exact flipNat _ _
  · rename_i l k
    simp only [StructuralTrace.tagCmp]
    rw [←flipNat l.length k.length]
    cases h:Ord.compare l.length k.length <;> simp [h,flip]
    exact flipList hs l k

theorem flipPath {cross back : Nat→Nat→Ordering} (hs : ∀ i j,flip (cross i j)=back j i)
    (p q : StructuralTrace.Path) : flip (StructuralTrace.pathCmp cross p q)=StructuralTrace.pathCmp back q p := by
  induction p generalizing q with
  | nil=>cases q <;> rfl
  | cons a p ih=>
    cases q with
    | nil=>rfl
    | cons b q=>
      simp only [StructuralTrace.pathCmp]
      rw [←flipTag hs a.tag b.tag]
      cases h:StructuralTrace.tagCmp cross a.tag b.tag <;> simp [h,flip]
      exact ih q

theorem flipArgument {cross back : Nat→Nat→Ordering} (hs : ∀ i j,flip (cross i j)=back j i)
    (l k : Label) : flip (cmp l k cross)=cmp k l back := by
  simp only [cmp]
  rw [←flipNatCmp (weight l) (weight k)]
  cases e:StagedBH.natCmp (weight l) (weight k) <;> simp [e,flip]
  rw [←flipTokens (tokens (operator l)) (tokens (operator k))]
  cases e:pathCmp (tokens (operator l)) (tokens (operator k)) <;> simp [e,flip]
  cases l <;> cases k <;> try rfl
  exact flipPath hs _ _

end FiniteTrace.LazyFlat
