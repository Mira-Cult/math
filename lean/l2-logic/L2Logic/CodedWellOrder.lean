import L2Logic.CodedGraphs

/-! The no-descending-graph well-ordering formula over the actual L2
coded roster. Only domain and comparison use supplied arithmetic
representations. All function-graph and quantifier syntax is fixed
here. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open PALogic.Spec.PA L2

def g (i u : Nat) : L2.Form := graphMember 0 3 (.var i) (.var u)
def gNext : L2.Form := graphMember 0 3 (.succ (.var 0)) (.var 2)
def totalGraph : L2.Form := .all0 0 (.ex0 1 (g 0 1))
def singleGraph : L2.Form :=
  .all0 0 (.all0 1 (.all0 2 (.imp (g 0 1) (.imp (g 0 2) (.eq (.var 1) (.var 2))))))
def legalGraph (domain : L2.Form) : L2.Form :=
  .all0 0 (.all0 1 (.imp (g 0 1) domain))
def descendingGraph (less : L2.Form) : L2.Form :=
  .all0 0 (.all0 1 (.all0 2 (.imp (g 0 1) (.imp gNext less))))
def badGraph (dom less : L2.Form) : L2.Form :=
  .and totalGraph (.and singleGraph (.and (legalGraph dom) (descendingGraph less)))
def wellOrderFormula (dom less : L2.Form) : L2.Form := .all1 0 (.neg (badGraph dom less))

def Graph (R : Real) (i : Nat) (f : Nat→Nat) : Prop :=
  ∀ x y, member R i (pair x y) ↔ f x=y

theorem total_exact (R : Real) (a b : Assignment) :
    holds R a b totalGraph ↔ ∀ i, ∃ u, member R (lookup b 0) (pair i u) := by
  change (∀ i, holds R ((0,i)::a) b (.ex0 1 (g 0 1))) ↔ _
  simp only [holdsEx0,g]
  apply forall_congr' fun i => ?_
  apply exists_congr fun u => ?_
  rw [graphMember_exact _ _ _ _ _ _ _ (by decide) (by decide)]
  simp [Term.eval,lookup]

theorem single_exact (R : Real) (a b : Assignment) :
    holds R a b singleGraph ↔ ∀ i u v,
      member R (lookup b 0) (pair i u) → member R (lookup b 0) (pair i v) → u=v := by
  change (∀ i u v, holds R ((2,v)::(1,u)::(0,i)::a) b (g 0 1) →
    holds R ((2,v)::(1,u)::(0,i)::a) b (g 0 2) → u=v) ↔ _
  simp only [g]
  apply forall_congr' fun i => forall_congr' fun u => forall_congr' fun v => ?_
  rw [graphMember_exact _ _ _ _ _ _ _ (by decide) (by decide),
      graphMember_exact _ _ _ _ _ _ _ (by decide) (by decide)]
  simp [Term.eval,lookup]

theorem legal_exact (R : Real) (a b : Assignment) (dom : L2.Form) (D : Nat→Prop)
    (rep : ∀ i u, holds R ((1,u)::(0,i)::a) b dom ↔ D u) :
    holds R a b (legalGraph dom) ↔ ∀ i u, member R (lookup b 0) (pair i u) → D u := by
  change (∀ i u, holds R ((1,u)::(0,i)::a) b (g 0 1) → holds R ((1,u)::(0,i)::a) b dom) ↔ _
  simp only [g]
  apply forall_congr' fun i => forall_congr' fun u => ?_
  rw [graphMember_exact _ _ _ _ _ _ _ (by decide) (by decide),rep]
  simp [Term.eval,lookup]

theorem descending_exact (R : Real) (a b : Assignment) (cmp : L2.Form) (r : Nat→Nat→Prop)
    (rep : ∀ i u v, holds R ((2,v)::(1,u)::(0,i)::a) b cmp ↔ r v u) :
    holds R a b (descendingGraph cmp) ↔
    ∀ i u v, member R (lookup b 0) (pair i u) → member R (lookup b 0) (pair (i+1) v) → r v u := by
  change (∀ i u v, holds R ((2,v)::(1,u)::(0,i)::a) b (g 0 1) →
    holds R ((2,v)::(1,u)::(0,i)::a) b gNext → holds R ((2,v)::(1,u)::(0,i)::a) b cmp) ↔ _
  simp only [g,gNext]
  apply forall_congr' fun i => forall_congr' fun u => forall_congr' fun v => ?_
  rw [graphMember_exact _ _ _ _ _ _ _ (by decide) (by decide),
      graphMember_exact _ _ _ _ _ _ _ (by decide) (by decide),rep]
  simp [Term.eval,lookup]

theorem badGraph_exact (R : Real) (a b : Assignment) (dom cmp : L2.Form) (D : Nat→Prop) (r : Nat→Nat→Prop)
    (repD : ∀ i u, holds R ((1,u)::(0,i)::a) b dom ↔ D u)
    (repR : ∀ i u v, holds R ((2,v)::(1,u)::(0,i)::a) b cmp ↔ r v u) :
    holds R a b (badGraph dom cmp) ↔
    ∃ f : Nat→Nat, Graph R (lookup b 0) f ∧ (∀ n, D (f n)) ∧ ∀ n, r (f (n+1)) (f n) := by
  rw [badGraph,holdsAnd,holdsAnd,holdsAnd,total_exact,single_exact,legal_exact _ _ _ _ _ repD,descending_exact _ _ _ _ _ repR]
  constructor
  · rintro ⟨total,single,legal,desc⟩
    let f := fun i => Classical.choose (total i)
    have ok i := Classical.choose_spec (total i)
    have graph : Graph R (lookup b 0) f := by
      intro i y
      constructor
      · intro h; exact single i (f i) y (ok i) h
      · intro h; exact h ▸ ok i
    exact ⟨f,graph,fun n => legal n _ (ok n), fun n => desc n _ _ (ok n) (ok (n+1))⟩
  · rintro ⟨f,graph,legal,desc⟩
    refine ⟨fun n => ⟨f n,(graph n _).mpr rfl⟩,?_ ,?_ ,?_⟩
    · intro i u v hu hv
      exact ((graph i u).mp hu).symm.trans ((graph i v).mp hv)
    · intro i u hu; exact ((graph i u).mp hu) ▸ legal i
    · intro i u v hu hv
      exact ((graph (i+1) v).mp hv) ▸ (((graph i u).mp hu) ▸ desc i)

theorem codedWellOrder_exact {R S : Real} (h : Compositional R S)
    (a b : Assignment) (dom cmp : L2.Form) (D : Nat→Prop) (r : Nat→Nat→Prop)
    (repD : ∀ I i u, holds R ((1,u)::(0,i)::a) ((0,I)::b) dom ↔ D u)
    (repR : ∀ I i u v, holds R ((2,v)::(1,u)::(0,i)::a) ((0,I)::b) cmp ↔ r v u) :
    Sat S a b (wellOrderFormula dom cmp) ↔
    ∀ (I : Nat) (f : Nat→Nat), Graph R I f → (∀ n, D (f n)) → ¬ ∀ n, r (f (n+1)) (f n) := by
  rw [adequacy h]
  change (∀ I, ¬ holds R a ((0,I)::b) (badGraph dom cmp)) ↔ _
  simp only [badGraph_exact _ _ _ _ _ _ _ (repD _) (repR _)]
  constructor
  · intro h I f hf hd hr
    exact h I ⟨f,by simpa [lookup] using hf,hd,hr⟩
  · intro h I bad
    obtain ⟨f,hf,hd,hr⟩ := bad
    exact h I f (by simpa [lookup] using hf) hd hr

#print axioms badGraph_exact
#print axioms codedWellOrder_exact
end L2Logic.CodedOmega
