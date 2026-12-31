import ParameterFreeReaders.BuchholzIDLogicalHead
import ParameterFreeReaders.BuchholzIDDegree

namespace ParameterFreeReaders.Buchholz.ID

theorem Sequent.positive_mono {Γ : Sequent} {i j : Nat} (h : Γ.positive i) (hh : i≤j) :
    Γ.positive j := fun p hp=>p.pos_mono hh (h p hp)

theorem Sequent.positive_sub {Γ Δ : Sequent} {i : Nat} (h : Γ.positive i) (hs : Δ.Sub Γ) :
    Δ.positive i := fun p hp=>h p (hs p hp)

theorem Sequent.positive_append {Γ Δ : Sequent} {i : Nat} (h : Γ.positive i) (g : Δ.positive i) :
    (Γ++Δ).positive i := by
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact h p hp
  · exact g p hp

theorem OrdinaryRule.minorPositive (B : Bank) (r : OrdinaryRule) (i n : Nat)
    (hp : r.principal.positive i) (hr : r.logical B) (hc : r.complex=false) :
    (r.minor B n).positive i := by
  intro p hm
  cases r with
  | conj A C =>
    have h : (Formula.conj A C).pos i := hp _ (by simp [OrdinaryRule.principal])
    change p∈(if n=0 then [A] else [C]) at hm
    split at hm
    · have he := List.mem_singleton.mp hm; subst p; exact h.1
    · have he := List.mem_singleton.mp hm; subst p; exact h.2
  | disj A C r =>
    have h : (Formula.disj A C).pos i := hp _ (by simp [OrdinaryRule.principal])
    have he := List.mem_singleton.mp hm
    subst p
    split <;> first | exact h.1 | exact h.2
  | all A =>
    have h : A.pos i := hp (.all A) (by simp [OrdinaryRule.principal])
    have he := List.mem_singleton.mp hm
    subst p
    exact (Formula.pos_subst _ _ _).2 h
  | ex A t =>
    have h : A.pos i := hp (.ex A) (by simp [OrdinaryRule.principal])
    have he := List.mem_singleton.mp hm
    subst p
    exact (Formula.pos_subst _ _ _).2 h
  | closure j t =>
    have h : (Formula.row j t true).pos i := hp _ (by simp [OrdinaryRule.principal])
    have hj : j≤i := by change j<i ∨ (j=i ∧ true=true) at h; omega
    have hA : (B.operator j).pos j := by
      cases ho : B.operators[j]? with
      | none => simp [Bank.operator,ho,Formula.pos]
      | some A => simpa [Bank.operator,ho] using B.positive j A ho
    have he := List.mem_singleton.mp hm
    subst p
    exact (Formula.pos_subst _ _ _).2 (Formula.pos_mono _ hj hA)
  | cut C =>
    have hC : C.arithmeticLiteral := by
      rcases hr.1 with h|h
      · cases C with
        | row j t pos => cases pos <;> simp_all [Formula.complexCut,OrdinaryRule.complex]
        | _ => simp_all [Formula.complexCut,OrdinaryRule.complex]
      · exact h
    cases C with
    | arith s args pos =>
      by_cases hn : n=0
      · have he : p=.arith s args pos := by simpa [OrdinaryRule.minor,hn] using hm
        subst p; trivial
      · have he : p=.arith s args (!pos) := by simpa [OrdinaryRule.minor,hn,Formula.neg] using hm
        subst p; trivial
    | _ => cases hC

theorem LogicalChild.collapse {B : Bank} {truth : Nat → List Nat → Bool} {Γ : Sequent}
    {q : Proof} (h : LogicalChild B truth Γ q) (i : Nat) (hd : q.degree=0)
    (hp : Γ.positive i) : LogicalChild B truth Γ (.D i q) :=
  ⟨⟨hd,Sequent.positive_sub hp h.2.2,h.1⟩,h.2.1,h.2.2⟩

theorem LogicalChild.degreeReduce {B : Bank} {truth : Nat → List Nat → Bool} {Γ : Sequent}
    {q : Proof} (h : LogicalChild B truth Γ q) : LogicalChild B truth Γ (.E q) := h

theorem LogicalIndex.degreeZero {B : Bank} {truth : Nat → List Nat → Bool} {i : Nat} {h : Proof}
    (hh : LogicalIndex B truth i h) : h.degree=0 := by
  obtain ⟨q,rfl,hd,_⟩ := hh
  exact hd

theorem Exposure.good_collapse (B : Bank) (truth : Nat → List Nat → Bool) (Γ : Sequent)
    (e : Exposure) (i : Nat) (hg : e.good B truth Γ) (hp : Γ.positive i)
    (hd : e.degree=0) (hc : e.childDegree 0) : (e.collapse i).good B truth Γ := by
  cases e with
  | ax Δ => exact hg
  | rep q => exact hg.collapse i (Nat.eq_zero_of_le_zero hc) hp
  | ordinary r p =>
    refine ⟨hg.1,hg.2.1,?_⟩
    intro n q hq
    cases hr : p n with
    | none => simp [hr] at hq
    | some s =>
      have he : Proof.D i s=q := by simpa [collapse,mapTerms,hr] using hq
      subst q
      have hr0 : r.complex=false := by
        cases he : r.complex
        · rfl
        · simp [degree,Exposure.complex,he] at hd
      exact (hg.2.2 n s hr).collapse i (Nat.eq_zero_of_le_zero (hc n s hr))
        (Sequent.positive_append hp (r.minorPositive B i n (Sequent.positive_sub hp hg.2.1) hg.1 hr0))
  | high j a s E p =>
    by_cases hji : j<i
    · simp only [collapse,hji,↓reduceIte,good]
      refine ⟨hg.1,?_,?_⟩
      · apply hg.2.1.collapse i (Nat.eq_zero_of_le_zero hc.1)
        apply Sequent.positive_append hp
        intro r hr
        have he := List.mem_singleton.mp hr; subst r
        obtain ⟨t,rfl,_⟩ := hg.1
        exact Or.inl hji
      · intro q hq
        apply (hg.2.2 q hq).collapse i (Nat.eq_zero_of_le_zero (hc.2 q (by simp [hq.degreeZero])))
        exact Sequent.positive_append hp (Sequent.positive_sub (Sequent.positive_mono hq.positive (Nat.le_of_lt hji)) (Sequent.remove_sub _ _))
    · simp only [collapse,hji,↓reduceIte,good]
      have hle : i≤j := by omega
      have hj : (Γ++[a]).positive j := by
        apply Sequent.positive_append (Sequent.positive_mono hp hle)
        intro r hr
        have he := List.mem_singleton.mp hr; subst r
        obtain ⟨t,rfl,_⟩ := hg.1
        exact Or.inr ⟨rfl,rfl⟩
      have hq : LogicalIndex B truth j (.D j s) :=
        ⟨s,rfl,Nat.eq_zero_of_le_zero hc.1,Sequent.positive_sub hj hg.2.1.2.2,hg.2.1.2.1,hg.2.1.1⟩
      have hchild := hg.2.2 (.D j s) hq
      have hsub : (Γ++((Proof.D j s).sequent B).remove [a]).Sub Γ := by
        intro r hr
        rcases List.mem_append.mp hr with h|h
        · exact h
        · obtain ⟨hr,hn⟩ := Sequent.mem_remove.mp h
          rcases List.mem_append.mp (hg.2.1.2.2 r hr) with h|h
          · exact h
          · exact False.elim (hn h)
      exact (hchild.weaken hsub).collapse i (Nat.eq_zero_of_le_zero (hc.2 _ (by simp [hq.degreeZero]))) hp

theorem Exposure.good_degreeReduce (B : Bank) (truth : Nat → List Nat → Bool) (Γ : Sequent)
    (e : Exposure) (hg : e.good B truth Γ) (hcc : e.cutChildren) :
    e.degreeReduce.good B truth Γ := by
  cases e with
  | ax Δ => exact hg
  | rep q => exact hg.degreeReduce
  | high i a s E p =>
    exact ⟨hg.1,hg.2.1.degreeReduce,fun q hq=>(hg.2.2 q hq).degreeReduce⟩
  | ordinary r p =>
    by_cases hc : r.complex=true
    · cases r with
      | cut C =>
        obtain ⟨x,y,hx,hy⟩ := hcc
        simp only [degreeReduce,Exposure.complex,hc,↓reduceIte,hx,hy,OrdinaryRule.cutFormula,good]
        have hleft := hg.2.2 0 x hx
        have hright := hg.2.2 1 y hy
        refine ⟨⟨hg.1.1,hleft.1,hright.1⟩,?_,?_⟩
        · have hx' := hleft.2.1; have hy' := hright.2.1
          change x.free=[] at hx'
          change y.free=[] at hy'
          simp [Proof.closed,Proof.free,hg.1.2,hx',hy']
        · intro a ha
          rcases List.mem_append.mp ha with ha|ha
          · obtain ⟨ha,hn⟩ := Sequent.mem_remove.mp ha
            rcases List.mem_append.mp (hleft.2.2 a ha) with ha|ha
            · exact ha
            · exact False.elim (hn ha)
          · obtain ⟨ha,hn⟩ := Sequent.mem_remove.mp ha
            rcases List.mem_append.mp (hright.2.2 a ha) with ha|ha
            · exact ha
            · exact False.elim (hn ha)
      | _ => cases hc
    · simp only [degreeReduce,Exposure.complex,hc,mapTerms,good]
      refine ⟨hg.1,hg.2.1,?_⟩
      intro n q hq
      cases hr : p n with
      | none => simp [hr] at hq
      | some s =>
        have he : Proof.E s=q := by simpa [hr] using hq
        subst q
        exact (hg.2.2 n s hr).degreeReduce

#print axioms Exposure.good_collapse
#print axioms Exposure.good_degreeReduce

end ParameterFreeReaders.Buchholz.ID
