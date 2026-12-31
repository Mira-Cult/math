import OrdinalAnalysisAdaptersBuchholzMathlib436.ClassicalAnchorSyntax
set_option autoImplicit false
namespace OrdinalAnalysis.ClassicalAnchors
open HereditaryGoodstein ClassicalPolynomial
universe u
theorem beforeConsIff {X : Type u} {r : X→X→Prop}
    {a b t u : Tree X} {x y : X} :
    Before r (.cons a x t) (.cons b y u) ↔
      Before r a b ∨ a=b ∧ (r x y ∨ x=y ∧ Before r t u) := by
  constructor
  · intro h
    cases h with
    | exp h=>exact .inl h
    | coeff h=>exact .inr ⟨rfl,.inl h⟩
    | tail h=>exact .inr ⟨rfl,.inr ⟨rfl,h⟩⟩
  · rintro (h|⟨rfl,h|⟨rfl,h⟩⟩)
    · exact .exp h
    · exact .coeff h
    · exact .tail h

/-- A trace comparator agrees with the literal hereditary labels after
the actual cross-support substitution, not merely their weights. -/
theorem treeCmpCross {X : Type u} (r : X→X→Prop) (f g : Nat→X)
    (cross : Nat→Nat→Ordering) (a b : Tree Nat)
    (h : ∀ i∈support a, ∀ j∈support b,
      (cross i j=.lt ↔ r (f i) (g j)) ∧ (cross i j=.eq ↔ f i=g j)) :
    (treeCmp cross a b=.lt ↔ Before r (map f a) (map g b)) ∧
    (treeCmp cross a b=.eq ↔ map f a=map g b) := by
  induction a generalizing b with
  | nil=>
    cases b with
    | nil=>simp [treeCmp,map];intro h;cases h
    | cons=>simp [treeCmp,map];exact .nil _ _ _
  | cons a x t ia it=>
    cases b with
    | nil=>simp [treeCmp,map];intro h;cases h
    | cons b y u=>
      have ha:=ia b (fun i hi j hj=>h i (by simp [support,hi]) j (by simp [support,hj]))
      have ht:=it u (fun i hi j hj=>h i (by simp [support,hi]) j (by simp [support,hj]))
      have hc:=h x (by simp [support]) y (by simp [support])
      simp only [treeCmp,map,beforeConsIff,Tree.cons.injEq,←ha.1,←ha.2,←ht.1,←ht.2,←hc.1,←hc.2]
      cases e : treeCmp cross a b <;> cases k : cross x y <;> simp_all

theorem natCmpExact (a b : Nat) :
    (StagedBH.natCmp a b=.lt ↔ a<b) ∧ (StagedBH.natCmp a b=.eq ↔ a=b) := by
  rcases Nat.lt_trichotomy a b with h|rfl|h
  · simp [StagedBH.natCmp_lt h,h,ne_of_lt h]
  · simp
  · simp [StagedBH.natCmp_gt h,Nat.not_lt_of_ge h.le,Ne.symm (ne_of_lt h)]

theorem treeCmpNat (a b : Tree Nat) :
    (treeCmp StagedBH.natCmp a b=.lt ↔ Before (·<·) a b) ∧
    (treeCmp StagedBH.natCmp a b=.eq ↔ a=b) := by
  have m : ∀ t : Tree Nat, map id t=t := by intro t;induction t <;> simp_all [map]
  simpa only [m] using treeCmpCross (fun x y : Nat=>x<y) id id StagedBH.natCmp a b (fun i _ j _=>natCmpExact i j)

theorem treeCheckExact (t : Tree Nat) :
    treeCheck t=true ↔ Legal (·<·) t := by
  induction t with
  | nil=>exact ⟨fun _=>.nil,fun _=>rfl⟩
  | cons a x t ia it=>
    have head : ∀ (t : Tree Nat), (match t with | .nil=>true | .cons b _ _=>treeCmp StagedBH.natCmp b a == .lt)=true ↔
        HeadBelow (·<·) a t := by
      intro t
      cases t with
      | nil=>simp [HeadBelow]
      | cons b y u=>simpa [HeadBelow] using (treeCmpNat b a).1
    rw [treeCheck.eq_def]
    rw [Bool.and_eq_true,Bool.and_eq_true,ia,it]
    constructor
    · rintro ⟨⟨ha,ht⟩,hb⟩;exact .cons ha ht ((head t).mp hb)
    · intro h;cases h with | cons ha ht hb=>exact ⟨⟨ha,ht⟩,(head t).mpr hb⟩

theorem coverageExact (a : Trace) (n : Nat) :
    a.coverage n=true ↔ ∀ i : Nat, i∈a.indices ↔ i<n := by
  simp only [Trace.coverage,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range,List.contains_iff_mem]
  constructor
  · intro h i;exact ⟨h.1 i,h.2 i⟩
  · intro h;exact ⟨fun i=>(h i).mp,fun i=>(h i).mpr⟩
#print axioms treeCmpCross
#print axioms treeCheckExact
#print axioms coverageExact
end OrdinalAnalysis.ClassicalAnchors
