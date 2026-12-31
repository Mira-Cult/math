import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinWordEncoding
set_option autoImplicit false
namespace OrdinalAnalysis.HereditaryGoodstein
open Ordinal Set ParameterFreeReaders.Buchholz.Relative
noncomputable section
variable {o : Ordinal.{0}} (C : GCollapse o)
attribute [local instance] Classical.propDecidable

def DataMem (x : Set.Iio o) : Tree (Set.Iio o)→Prop
  | .nil=>False
  | .cons a _ t=>x∈support a ∨ DataMem x t

theorem dataMemSupport {t : Tree (Set.Iio o)} {x : Set.Iio o} (h : DataMem x t) : x∈support t := by
  induction t with
  | nil=>exact False.elim h
  | cons a c t ia it=>
    rcases h with h|h
    · simp [support,h]
    · simp [support,it h]

theorem addExpData {x : Set.Iio o} {e t : Tree (Set.Iio o)} :
    DataMem x (addExp C e t) ↔ x∈support e ∨ DataMem x t := by
  cases t with
  | nil=>simp [addExp,DataMem]
  | cons b c t=>
    by_cases h:e=b
    · subst b;simp [addExp,DataMem]
    · simp [addExp,h,DataMem]

theorem addExpSupportBound {x : Set.Iio o} {e t : Tree (Set.Iio o)}
    (ht : CountBound C t) (h : x∈support (addExp C e t)) :
    x∈support e ∨ x∈support t ∨ x.val<(reserve C).val := by
  cases t with
  | nil=>
    simp [addExp,support] at h
    rcases h with h|rfl
    · exact .inl h
    · exact .inr (.inr (baseBelowReserve C))
  | cons b c t=>
    by_cases he:e=b
    · subst b
      simp [addExp,support] at h
      rcases h with h|rfl|h
      · exact .inl h
      · exact .inr (.inr (bumpBelowReserve C ht.1))
      · exact .inr (.inl (by simp [support,h]))
    · simp only [addExp,ite_eq_right he,support,List.mem_append,List.mem_cons] at h
      rcases h with h|rfl|h
      · exact .inl h
      · exact .inr (.inr (baseBelowReserve C))
      · exact .inr (.inl (by simp [support,h]))

theorem wordEncCount (w : Word (Set.Iio o)) : CountBound C (wordEnc C w) := by
  induction w with
  | zero=>trivial
  | atom x t it=>exact addExpCount C it
  | pos i a t ia it=>exact addExpCount C it

theorem wordEncSupport (w : Word (Set.Iio o)) (x : Set.Iio o) (h : x∈Support w) :
    DataMem x (wordEnc C w) := by
  induction w with
  | zero=>simp [Support] at h
  | atom y t it=>
    apply (addExpData C).mpr
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl (by simp [wrap,support])
    · exact .inr (it h)
  | pos i a t ia it=>
    apply (addExpData C).mpr
    rcases List.mem_append.mp h with h|h
    · exact .inl (by simp [highExp,wrap,support,dataMemSupport (ia h)])
    · exact .inr (it h)

theorem wordEncSupportBound (w : Word (Set.Iio o)) (x : Set.Iio o)
    (h : x∈support (wordEnc C w)) : x∈Support w ∨ x.val≤(reserve C).val := by
  induction w with
  | zero=>simp [wordEnc,support] at h
  | atom y t it=>
    rcases addExpSupportBound C (wordEncCount C t) h with h|h|h
    · have e : x=y := by simpa [wrap,support] using h
      subst y;exact .inl (by simp [Support])
    · rcases it h with e|e
      · exact .inl (by simp [Support,e])
      · exact .inr e
    · exact .inr h.le
  | pos i a t ia it=>
    rcases addExpSupportBound C (wordEncCount C t) h with h|h|h
    · simp only [highExp,wrap,support,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with (h|e)|e
      · rcases ia h with e|e
        · exact .inl (by simp [Support,e])
        · exact .inr e
      · subst x;exact .inr le_rfl
      · subst x;exact .inr le_rfl
    · rcases it h with e|e
      · exact .inl (by simp [Support,e])
      · exact .inr e
    · exact .inr h.le

abbrev W1 (o : Ordinal.{0}) := {w : Word (Set.Iio o) // ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o=>x.val<y.val) w}
def wordLift (w : W1 o) : G (fun x y : Set.Iio o=>x.val<y.val) :=
  ⟨wrap (reserve C) (wordEnc C w.val),wrapLegal _ (wordEncLegal C w.property)⟩
def wordTheta (w : W1 o) : Set.Iio o := C.theta (wordLift C w)

theorem wordThetaSupport (w : W1 o) (x : Set.Iio o) (h : x∈Support w.val) :
    x.val<(wordTheta C w).val :=
  C.support_lt _ _ (by simp [wordLift,wrap,support,dataMemSupport (wordEncSupport C _ _ h)])
theorem wordThetaReserve (w : W1 o) : (reserve C).val<(wordTheta C w).val :=
  C.support_lt _ _ (by simp [wordLift,wrap,support])
theorem wordThetaCompare {w u : W1 o}
    (h : ParameterFreeReaders.Buchholz.Relative.Before (fun x y : Set.Iio o=>x.val<y.val) w.val u.val)
    (hs : ∀ x∈Support w.val, x.val<(wordTheta C u).val) :
    (wordTheta C w).val<(wordTheta C u).val := by
  apply C.comparison (wordLift C w) (wordLift C u) (.exp (wordEncBefore C w.property u.property h))
  intro x hx
  simp only [wordLift,wrap,support,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|rfl
  · rcases wordEncSupportBound C _ _ h with h|h
    · exact hs x h
    · exact h.trans_lt (wordThetaReserve C u)
  · exact wordThetaReserve C u

#print axioms wordThetaSupport
#print axioms wordThetaCompare
end
end OrdinalAnalysis.HereditaryGoodstein
