import CollapsingOrdinals.StagedBH
/-! A semantic transfer for independent stagewise BH models. The ordinary
finite-trace BH construction supplies the model mathematically; this file
checks that the literal comparator implements its comparison. Local
well-foundedness plus the initial-block theorem yields global WF. -/
namespace StagedBH
universe u
variable {Trace : Type u}

structure Model (spec : TraceSpec Trace) (Good : Term Trace → Prop) where
  cmp : Term Trace → Term Trace → Ordering
  supGood : ∀ {a b}, Good a → b∈a.supports → Good b
  eqExact : ∀ {a b}, Good a → Good b → (cmp a b = .eq ↔ a=b)
  reverse : ∀ {a b}, Good a → Good b → (cmp a b = .gt ↔ cmp b a = .lt)
  trans : ∀ {a b c}, Good a → Good b → Good c → cmp a b=.lt → cmp b c=.lt → cmp a c=.lt
  dominate : ∀ {a b}, Good a → b∈a.supports → cmp b a=.lt
  stageLT : ∀ {a b}, Good a → Good b → a.stage<b.stage → cmp a b=.lt
  omegaSame : ∀ s n m, Good (Term.omega s n) → Good (Term.omega s m) →
    cmp (Term.omega s n) (Term.omega s m) = natCmp n m
  omegaLT : ∀ s n t xs, Good (Term.omega s n) → Good (Term.psi s t xs) →
    cmp (Term.omega s n) (Term.psi s t xs)=.lt
  interior : ∀ s t u xs ys, Good (Term.psi s t xs) → Good (Term.psi s u ys) →
    (∀ x, x∈xs → cmp x (.psi s u ys)=.lt) →
    (∀ y, y∈ys → cmp y (.psi s t xs)=.lt) →
    cmp (.psi s t xs) (.psi s u ys) = spec.cmp t u (incidenceCmp cmp xs ys)
  wfStage : ∀ n, WellFounded (fun a b : {x // Good x ∧ x.stage≤n} => cmp a.val b.val=.lt)

namespace Model
variable {spec : TraceSpec Trace} {Good : Term Trace → Prop} (M : Model spec Good)

private theorem someSupport {a b : Term Trace} (ag : Good a) (bg : Good b)
    (h : b.supports.any (fun u => M.cmp a u != .gt) = true) : M.cmp a b = .lt := by
  rw [List.any_eq_true] at h
  obtain ⟨u,hu,ha⟩ := h
  have ug := M.supGood bg hu
  have hb := M.dominate bg hu
  cases hc : M.cmp a u with
  | lt => exact M.trans ag ug bg hc hb
  | eq => obtain rfl := (M.eqExact ag ug).mp hc; exact hb
  | gt => simp [hc] at ha

private theorem noSupport {a b : Term Trace} (ag : Good a) (bg : Good b)
    (h : b.supports.any (fun u => M.cmp a u != .gt) = false) :
    ∀ u, u∈b.supports → M.cmp u a=.lt := by
  intro u hu
  have ug := M.supGood bg hu
  have hc : M.cmp a u = .gt := by
    by_cases ne : M.cmp a u = .gt
    · exact ne
    · have hh : b.supports.any (fun u => M.cmp a u != .gt) = true := by
        rw [List.any_eq_true]
        exact ⟨u,hu,by simp [ne]⟩
      rw [h] at hh; contradiction
  exact (M.reverse ag ug).mp hc

include M in
theorem correct : ∀ a b, Good a → Good b → compare spec a b=M.cmp a b := by
  have aux : ∀ n a b, a.size+b.size ≤ n → Good a → Good b → compare spec a b=M.cmp a b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b h ag bg
      have e := Nat.lt_trichotomy a.stage b.stage
      rcases e with hlt|heq|hgt
      · rw [StagedBH.stageLT spec hlt, M.stageLT ag bg hlt]
      · cases a with
        | omega s i =>
          cases b with
          | omega q j =>
            simp only [Term.stage] at heq; subst q
            rw [omegaCompare, M.omegaSame _ _ _ ag bg]
          | psi q t xs =>
            simp only [Term.stage] at heq; subst q
            rw [omegaBelowPsi', M.omegaLT _ _ _ _ ag bg]
        | psi s t xs =>
          cases b with
          | omega q j =>
            simp only [Term.stage] at heq; subst q
            rw [psiAboveOmega, ← (M.reverse ag bg).mpr (M.omegaLT _ _ _ _ bg ag)]
          | psi q u ys =>
            simp only [Term.stage] at heq; subst q
            rw [psiEquation]
            have hx : ∀ x, x∈xs → x.size < (Term.psi s t xs).size := fun x hx => Term.supportSmaller _ _ hx
            have hy : ∀ y, y∈ys → y.size < (Term.psi s u ys).size := fun y hy => Term.supportSmaller _ _ hy
            have h1 : ys.any (fun y => compare spec (.psi s t xs) y != .gt) =
                ys.any (fun y => M.cmp (.psi s t xs) y != .gt) := by
              apply listAnyCongr
              intro y hh
              have hsmall := hy y hh
              rw [ih _ (by omega) _ _ (Nat.le_refl _) ag (M.supGood bg hh)]
            have h2 : xs.any (fun x => compare spec (.psi s u ys) x != .gt) =
                xs.any (fun x => M.cmp (.psi s u ys) x != .gt) := by
              apply listAnyCongr
              intro x hh
              have hsmall := hx x hh
              rw [ih _ (by omega) _ _ (Nat.le_refl _) bg (M.supGood ag hh)]
            have h3 : incidenceCmp (compare spec) xs ys = incidenceCmp M.cmp xs ys := by
              apply incidenceCongr
              intro x hh y hhh
              have hsmall := hx x hh; have hsmall' := hy y hhh
              exact ih _ (by omega) _ _ (Nat.le_refl _) (M.supGood ag hh) (M.supGood bg hhh)
            rw [h1,h2,h3]
            cases hy' : ys.any (fun y => M.cmp (.psi s t xs) y != .gt) with
            | true =>
              simp only [↓reduceIte]
              exact (M.someSupport ag bg hy').symm
            | false =>
              simp only [Bool.false_eq_true,↓reduceIte]
              cases hx' : xs.any (fun x => M.cmp (.psi s u ys) x != .gt) with
              | true =>
                simp only [↓reduceIte]
                exact ((M.reverse ag bg).mpr (M.someSupport bg ag hx')).symm
              | false =>
                simp only [Bool.false_eq_true,↓reduceIte]
                exact (M.interior s t u xs ys ag bg (M.noSupport bg ag hx') (M.noSupport ag bg hy')).symm
      · rw [StagedBH.stageGT spec hgt, (M.reverse ag bg).mpr (M.stageLT bg ag hgt)]
  intro a b
  exact aux _ a b (Nat.le_refl _)

include M in
theorem comparisonWFStage (n : Nat) :
    WellFounded (fun a b : {x // Good x ∧ x.stage≤n} => compare spec a.val b.val=.lt) := by
  apply Subrelation.wf _ (M.wfStage n)
  intro a b h
  rw [← M.correct _ _ a.property.1 b.property.1]
  exact h

include M in
theorem comparisonWF : WellFounded (fun a b : {x // Good x} => compare spec a.val b.val=.lt) :=
  unionWF spec Good M.comparisonWFStage

#print axioms correct
#print axioms comparisonWFStage
#print axioms comparisonWF
end Model
end StagedBH
