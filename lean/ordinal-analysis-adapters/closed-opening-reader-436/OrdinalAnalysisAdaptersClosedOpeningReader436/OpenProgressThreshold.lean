import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressShape
import Mathlib.SetTheory.Ordinal.Principal
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Ordinal
open scoped Ordinal
noncomputable section
variable (R : Nat→Nat→Prop) [IsWellOrder Nat R] (baseTruth : Nat→List Nat→Bool) (r p b : Nat)

def thresholds (Γ : Sequent) (y : Nat) : Prop := ¬R b y ∧ ∀ f∈Γ, f≠E r p → ¬satAt R baseTruth p y f

theorem thresholdsSub {Γ Δ : Sequent} (h : Δ.Sub Γ) (y : Nat) (hy : thresholds R baseTruth r p b Γ y) : thresholds R baseTruth r p b Δ y :=
  ⟨hy.1,fun f hf hn=>hy.2 f (h f hf) hn⟩

theorem thresholdsAppend {Γ Δ : Sequent} (y : Nat) (hΓ : thresholds R baseTruth r p b Γ y)
    (hΔ : ∀ f∈Δ,f≠E r p→¬satAt R baseTruth p y f) : thresholds R baseTruth r p b (Γ++Δ) y := by
  refine ⟨hΓ.1,?_⟩
  intro f hf hn
  exact (List.mem_append.mp hf).elim (fun hf=>hΓ.2 f hf hn) (fun hf=>hΔ f hf hn)

theorem thresholdsOne {Γ : Sequent} {a : Formula} (y : Nat) (hΓ : thresholds R baseTruth r p b Γ y)
    (ha : ¬satAt R baseTruth p y a) : thresholds R baseTruth r p b (Γ++[a]) y := by
  apply thresholdsAppend _ _ _ _ _ y hΓ
  intro f hf hn; exact List.mem_singleton.mp hf ▸ ha

theorem E_not_rankZero : (E r p).rank≠0 := by simp [E,Ebody,P,Formula.rank]

theorem axThresholdEmpty {Γ Δ : Sequent} (hsub : Δ.Sub Γ) (ha : ∀ y, ClosedAxValid (thresholdTruth R baseTruth p y) Δ)
    (y : Nat) : ¬thresholds R baseTruth r p b Γ y := by
  intro h
  rcases ha y with hax|hax
  · obtain ⟨a,hm,hn,hr⟩:=hax
    have he : a≠E r p := fun e=>E_not_rankZero r p (e ▸ hr)
    have he' : a.neg≠E r p := fun e=>E_not_rankZero r p (e ▸ (a.rank_neg.trans hr))
    have h1:=h.2 a (hsub _ hm) he
    have h2:=h.2 a.neg (hsub _ hn) he'
    exact h2 ((satNeg _ _ _).2 h1)
  · obtain ⟨s,xs,pos,hm,ht⟩:=hax (fun _=>0)
    exact h.2 _ (hsub _ hm) (by intro e; cases e) ht

private theorem partitionUpper {I L U : Nat→Prop} {a : Ordinal.{0}}
    (hp : ∀ x,I x→L x∨U x) (ho : ∀ x y,L x→U y→R x y)
    (hl : orderType R L<ω^a) (hu : orderType R U<ω^a) : orderType R I<ω^a :=
  (orderedUnionBound R hp ho).trans_lt (isPrincipal_add_omega0_opow _ hl hu)

private theorem splitPointUpper {I J : Nat→Prop} {a : Ordinal.{0}} (x : Nat) (ha : 0<a)
    (hJ : ∀ y,I y→y≠x→J y) (hj : orderType R J<ω^a) : orderType R I<ω^a := by
  let L := fun y=>I y ∧ R y x
  let U := fun y=>I y ∧ R x y
  let M := fun y=>I y ∧ ¬R y x
  have hL : orderType R L<ω^a := (subsetType R (I:=L) (J:=J) (fun y hy=>hJ _ hy.1 (fun e=>((IsWellOrder.wf (r:=R)).irrefl.irrefl x) (e ▸ hy.2)))).trans_lt hj
  have hU : orderType R U<ω^a := (subsetType R (I:=U) (J:=J) (fun y hy=>hJ _ hy.1 (fun e=>((IsWellOrder.wf (r:=R)).irrefl.irrefl x) (e ▸ hy.2)))).trans_lt hj
  have hsingle : orderType R (fun y=>y=x)<ω^a := (singletonTypeBound R x).trans_lt (by simpa using (opow_lt_opow_iff_right one_lt_omega0).2 ha)
  have hM : orderType R M<ω^a := partitionUpper R (I:=M) (L:=fun y=>y=x) (U:=U)
    (fun y hy=>by rcases trichotomous_of R y x with hh|hh|hh; exact False.elim (hy.2 hh); exact Or.inl hh; exact Or.inr ⟨hy.1,hh⟩)
    (fun y z eq hz=>eq.symm ▸ hz.2) hsingle hU
  have hcover : ∀ y,I y→L y∨M y := by
    classical
    intro y hy
    by_cases h : R y x
    · exact Or.inl ⟨hy,h⟩
    · exact Or.inr ⟨hy,h⟩
  apply partitionUpper R hcover _ hL hM
  intro y z hy hz
  rcases trichotomous_of R x z with hh|hh|hh
  · exact IsTrans.trans _ _ _ hy.2 hh
  · exact hh ▸ hy.2
  · exact False.elim (hz.2 hh)

/-- Rule-local threshold bounds.  The inputs are strict bounds on the
actual parent context plus each indicated minor; weakening and retention
are dealt with before applying this lemma. -/
theorem ordinaryThresholdBound (hpr : r≠p) (hR : ∀ z x,baseTruth r [z,x]=true ↔ R z x)
    (B : Bank) (Γ : Sequent) (rule : OrdinaryRule) (hΓ : AllowedSequent r p Γ)
    (hp : rule.principal.Sub Γ) (hl : rule.logical B) (hz : rule.complex=false)
    (a : Ordinal.{0}) (ha : 0<a)
    (bound : ∀ n,rule.accepts n→ orderType R (thresholds R baseTruth r p b (Γ++rule.minor B n))<ω^a) :
    orderType R (thresholds R baseTruth r p b Γ)≤ω^a := by
  classical
  cases rule with
  | ex A t =>
    have hA:=Allowed.exShape (hΓ (.ex A) (hp _ (by simp [OrdinaryRule.principal])))
    subst A
    obtain ⟨x,rfl⟩:=closedNum hl.2
    have hminor := bound 0 rfl
    simp only [OrdinaryRule.minor,EbodyAt] at hminor
    apply (splitPointUpper R x ha (J:=thresholds R baseTruth r p b (Γ++[witness r p x])) _ hminor).le
    intro y hy hn
    exact thresholdsOne R baseTruth r p b y hy (fun h=>hn ((witnessSat R baseTruth r p hpr hR x y).1 h))
  | conj A C =>
    obtain ⟨x,hA,hC⟩:=Allowed.conjShape (hΓ (.conj A C) (hp _ (by simp [OrdinaryRule.principal])))
    subst A; subst C
    let I := thresholds R baseTruth r p b Γ
    let L := fun y=>I y ∧ R y x
    let U := fun y=>I y ∧ R x y
    have leftB:=bound 1 (by change 1<2; omega)
    have rightB:=bound 0 (by change 0<2; omega)
    simp only [OrdinaryRule.minor,one_ne_zero,ite_false,ite_true] at leftB rightB
    have hL : orderType R L<ω^a := (subsetType R (I:=L) (J:=thresholds R baseTruth r p b (Γ++[cone r p x]))
      (fun y hy=>thresholdsOne R baseTruth r p b y hy.1 (fun h=>((coneSat R baseTruth r p hpr hR x y).1 h) hy.2))).trans_lt leftB
    have hU : orderType R U<ω^a := (subsetType R (I:=U) (J:=thresholds R baseTruth r p b (Γ++[P p (.num x) false]))
      (fun y hy=>thresholdsOne R baseTruth r p b y hy.1 (fun h=>((thresholdNeg R baseTruth p x y).1 h) hy.2))).trans_lt rightB
    apply (partitionUpper R (I:=I) (L:=L) (U:=U) _ _ hL hU).le
    · intro y hy
      rcases trichotomous_of R y x with hh|hh|hh
      · exact Or.inl ⟨hy,hh⟩
      · have hn := hy.2 (witness r p x) (hp _ (by simp [OrdinaryRule.principal,witness])) (by intro e; cases e)
        exact False.elim (hn ((witnessSat R baseTruth r p hpr hR x y).2 hh))
      · exact Or.inr ⟨hy,hh⟩
    · intro y z hy hz; exact IsTrans.trans _ _ _ hy.2 hz.2
  | all A =>
    obtain ⟨x,hA⟩:=Allowed.allShape (hΓ (.all A) (hp _ (by simp [OrdinaryRule.principal])))
    subst A
    apply initialCoverBound R (ω^a)
    intro y hy
    have hx : R y x := by
      by_contra h
      exact hy.2 (cone r p x) (hp _ (by simp [OrdinaryRule.principal,cone])) (by intro e; cases e)
        ((coneSat R baseTruth r p hpr hR x y).2 h)
    have hminor:=bound y trivial
    simp only [OrdinaryRule.minor,coneAt] at hminor
    refine ⟨thresholds R baseTruth r p b (Γ++[edge r p x (.num y)]),?_,hminor⟩
    intro z hz hzy
    apply thresholdsOne R baseTruth r p b z hz
    intro hh
    rcases (edgeSat R baseTruth r p hpr hR x y z).1 hh with hh|hh
    · exact hh hx
    · exact (IsWellOrder.wf (r:=R)).asymmetric _ _ hzy hh
  | disj A C right =>
    have hminor := bound 0 rfl
    apply ((subsetType R (J:=thresholds R baseTruth r p b (Γ++(OrdinaryRule.disj A C right).minor B 0)) _).trans_lt hminor).le
    intro y hy
    have hn:=hy.2 (.disj A C) (hp _ (by simp [OrdinaryRule.principal])) (by intro e; cases e)
    simp only [OrdinaryRule.minor]
    cases right
    · exact thresholdsOne R baseTruth r p b y hy (fun h=>hn (Or.inl h))
    · exact thresholdsOne R baseTruth r p b y hy (fun h=>hn (Or.inr h))
  | closure i t => exact False.elim (Allowed.noRow (hΓ (.row i t true) (hp _ (by simp [OrdinaryRule.principal]))))
  | cut C =>
    have hc := cutLiteralOfDegreeZero hl hz
    cases C with
    | arith s xs positive =>
      have h0 := bound 0 (by change 0<2; omega)
      have h1 := bound 1 (by change 1<2; omega)
      simp only [OrdinaryRule.minor,one_ne_zero,ite_false,ite_true,Formula.neg] at h0 h1
      let I := thresholds R baseTruth r p b Γ
      by_cases hs : s=p
      · subst s
        cases xs with
        | nil =>
          cases positive
          · apply (subsetType R (J:=thresholds R baseTruth r p b (Γ++[.arith p [] true])) (fun y hy=>thresholdsOne R baseTruth r p b y hy (by simp [sat,thresholdTruth]))).trans h1.le
          · apply (subsetType R (J:=thresholds R baseTruth r p b (Γ++[.arith p [] true])) (fun y hy=>thresholdsOne R baseTruth r p b y hy (by simp [sat,thresholdTruth]))).trans h0.le
        | cons t ts =>
          cases ts with
          | nil =>
            let x := t.eval (fun _=>0)
            let L := fun y=>I y ∧ ¬R x y
            let U := fun y=>I y ∧ R x y
            have hLbase (y : Nat) (hy : L y) : ¬satAt R baseTruth p y (.arith p [t] true) := by simpa [sat,thresholdTruth,x] using hy.2
            have hUbase (y : Nat) (hy : U y) : ¬satAt R baseTruth p y (.arith p [t] false) := by simpa [sat,thresholdTruth,x] using hy.2
            have hL : orderType R L<ω^a := by
              cases positive
              · exact (subsetType R (J:=thresholds R baseTruth r p b (Γ++[.arith p [t] true])) (fun y hy=>thresholdsOne R baseTruth r p b y hy.1 (hLbase y hy))).trans_lt h1
              · exact (subsetType R (J:=thresholds R baseTruth r p b (Γ++[.arith p [t] true])) (fun y hy=>thresholdsOne R baseTruth r p b y hy.1 (hLbase y hy))).trans_lt h0
            have hU : orderType R U<ω^a := by
              cases positive
              · exact (subsetType R (J:=thresholds R baseTruth r p b (Γ++[.arith p [t] false])) (fun y hy=>thresholdsOne R baseTruth r p b y hy.1 (hUbase y hy))).trans_lt h0
              · exact (subsetType R (J:=thresholds R baseTruth r p b (Γ++[.arith p [t] false])) (fun y hy=>thresholdsOne R baseTruth r p b y hy.1 (hUbase y hy))).trans_lt h1
            apply (partitionUpper R (I:=I) (L:=L) (U:=U) _ _ hL hU).le
            · intro y hy; by_cases h : R x y; exact Or.inr ⟨hy,h⟩;exact Or.inl ⟨hy,h⟩
            · intro y z hy hz
              rcases trichotomous_of R y x with h|h|h
              · exact IsTrans.trans _ _ _ h hz.2
              · exact h.symm ▸ hz.2
              · exact False.elim (hy.2 h)
          | cons u us =>
            cases positive
            · apply (subsetType R (J:=thresholds R baseTruth r p b (Γ++[.arith p (t::u::us) true])) (fun y hy=>thresholdsOne R baseTruth r p b y hy (by simp [sat,thresholdTruth]))).trans h1.le
            · apply (subsetType R (J:=thresholds R baseTruth r p b (Γ++[.arith p (t::u::us) true])) (fun y hy=>thresholdsOne R baseTruth r p b y hy (by simp [sat,thresholdTruth]))).trans h0.le
      · by_cases hc : baseTruth s (xs.map (NTerm.eval (fun _=>0)))=positive
        · apply (subsetType R (J:=thresholds R baseTruth r p b (Γ++[.arith s xs (!positive)])) _).trans h1.le
          intro y hy
          apply thresholdsOne R baseTruth r p b y hy
          simp [sat,thresholdTruth,hs,hc]
        · apply (subsetType R (J:=thresholds R baseTruth r p b (Γ++[.arith s xs positive])) _).trans h0.le
          intro y hy
          exact thresholdsOne R baseTruth r p b y hy (by simpa [sat,thresholdTruth,hs] using hc)
    | _ => cases hc

#print axioms axThresholdEmpty
#print axioms ordinaryThresholdBound
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
