import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinA4Map
import ParameterFreeReaders.BuchholzUTransport
set_option autoImplicit false
namespace OrdinalAnalysis.HereditaryGoodstein
open Ordinal Set
open scoped Ordinal
noncomputable section
variable {o : Ordinal.{0}} (C : GCollapse o)
attribute [local instance] Classical.propDecidable

def base : (Set.Iio o) := C.theta ⟨.nil,.nil⟩
def bump (x : (Set.Iio o)) : (Set.Iio o) := C.theta ⟨wrap x .nil,wrapLegal x .nil⟩
theorem bumpAbove (x : (Set.Iio o)) : x.val<(bump C x).val := C.support_lt _ _ (by simp [wrap,support])
theorem bumpMono {x y : (Set.Iio o)} (h : x.val<y.val) : (bump C x).val<(bump C y).val := by
  apply C.comparison ⟨wrap x .nil,wrapLegal x .nil⟩ ⟨wrap y .nil,wrapLegal y .nil⟩ (.coeff h)
  intro a ha
  have e : a=x := by simpa [support,wrap] using ha
  subst a
  exact h.trans (bumpAbove C y)
theorem baseBelowBump (x : (Set.Iio o)) : (base C).val<(bump C x).val :=
  C.comparison _ _ (.nil _ _ _) (by simp [support])

def reserve : (Set.Iio o) := C.theta ⟨wrap (base C) (wrap (base C) .nil),
    wrapLegal _ (wrapLegal _ .nil)⟩
theorem baseBelowReserve : (base C).val<(reserve C).val := C.support_lt _ _ (by simp [wrap,support])
theorem bumpBelowReserve {x : (Set.Iio o)} (h : x.val<(reserve C).val) : (bump C x).val<(reserve C).val := by
  apply C.comparison _ _ (.exp (.nil _ _ _))
  intro y hy
  have e : y=x := by simpa [wrap,support] using hy
  rwa [e]

def addExp (e : Tree (Set.Iio o)) : Tree (Set.Iio o)→Tree (Set.Iio o)
  | .nil=>.cons e (base C) .nil
  | .cons b c t=>if e=b then .cons e (bump C c) t else .cons e (base C) (.cons b c t)

def AtMost (e : Tree (Set.Iio o)) : Tree (Set.Iio o)→Prop
  | .nil=>True
  | .cons b _ _=>b=e ∨ Before (fun x y : Set.Iio o => x.val<y.val) b e

def CountBound : Tree (Set.Iio o)→Prop
  | .nil=>True
  | .cons _ c t=>c.val<(reserve C).val ∧ CountBound t

theorem addExpHead (e : Tree (Set.Iio o)) (t : Tree (Set.Iio o)) : ∃ c u, addExp C e t=.cons e c u := by
  cases t with
  | nil=>exact ⟨_,_,rfl⟩
  | cons b c t=>by_cases h:e=b <;> simp [addExp,h]
theorem addExpLegal {e t : Tree (Set.Iio o)} (he : Legal (fun x y : Set.Iio o => x.val<y.val) e) (ht : Legal (fun x y : Set.Iio o => x.val<y.val) t) (hh : AtMost e t) :
    Legal (fun x y : Set.Iio o => x.val<y.val) (addExp C e t) := by
  cases t with
  | nil=>exact .cons he .nil trivial
  | cons b c t=>
    by_cases h:e=b
    · subst b
      cases ht with
      | cons _ ht hb=>simpa [addExp] using (Legal.cons (x:=bump C c) he ht hb)
    · have hb : Before (fun x y : Set.Iio o => x.val<y.val) b e := hh.resolve_left (Ne.symm h)
      simpa [addExp,h] using (Legal.cons (x:=base C) he ht hb)

theorem addExpCount {e t : Tree (Set.Iio o)} (h : CountBound C t) : CountBound C (addExp C e t) := by
  cases t with
  | nil=>exact ⟨baseBelowReserve C,trivial⟩
  | cons b c t=>
    by_cases hh:e=b
    · simpa [addExp,hh,CountBound] using And.intro (bumpBelowReserve C h.1) h.2
    · simpa [addExp,hh,CountBound] using And.intro (baseBelowReserve C) h

theorem beforeIrrefl (t : Tree (Set.Iio o)) : ¬ Before (fun x y : Set.Iio o => x.val<y.val) t t := by
  induction t with
  | nil=>intro h;cases h
  | cons a x t ia it=>
    intro h;cases h with
    | exp h=>exact ia h
    | coeff h=>exact (lt_irrefl _) h
    | tail h=>exact it h

theorem beforeAsymm {a b : Tree (Set.Iio o)} (h : Before (fun x y : Set.Iio o => x.val<y.val) a b) : ¬Before (fun x y : Set.Iio o => x.val<y.val) b a := by
  induction h with
  | nil=>intro h;cases h
  | exp h ih=>intro h';cases h' with
    | exp h'=>exact ih h'
    | coeff h'=>exact beforeIrrefl _ h
    | tail h'=>exact beforeIrrefl _ h
  | coeff h=>intro h';cases h' with
    | exp h'=>exact beforeIrrefl _ h'
    | coeff h'=>exact (lt_asymm h h')
    | tail h'=>exact (lt_irrefl _) h
  | tail h ih=>intro h';cases h' with
    | exp h'=>exact beforeIrrefl _ h'
    | coeff h'=>exact (lt_irrefl _) h'
    | tail h'=>exact ih h'

theorem addExpMono {e t u : Tree (Set.Iio o)} (ht : AtMost e t) (hu : AtMost e u)
    (h : Before (fun x y : Set.Iio o => x.val<y.val) t u) : Before (fun x y : Set.Iio o => x.val<y.val) (addExp C e t) (addExp C e u) := by
  cases h with
  | nil b y u=>
    by_cases hb:e=b
    · simp [addExp,hb];exact .coeff (baseBelowBump C y)
    · simp [addExp,hb];exact .tail (.nil _ _ _)
  | @exp a b x y t u h=>
    by_cases ha:e=a
    · subst a
      rcases hu with e|e
      · subst b;exact False.elim (beforeIrrefl _ h)
      · exact False.elim (beforeAsymm h e)
    · by_cases hb:e=b
      · subst b; simp [addExp,ha];exact .coeff (baseBelowBump C y)
      · simp [addExp,ha,hb];exact .tail (.exp h)
  | @coeff a x y t u h=>
    by_cases ha:e=a
    · simp [addExp,ha];exact .coeff (bumpMono C h)
    · simp [addExp,ha];exact .tail (.coeff h)
  | @tail a x t u h=>
    by_cases ha:e=a
    · simp [addExp,ha];exact .tail h
    · simp [addExp,ha];exact .tail (.tail h)

theorem addExpDifferent {e f t u : Tree (Set.Iio o)} (h : Before (fun x y : Set.Iio o => x.val<y.val) e f) :
    Before (fun x y : Set.Iio o => x.val<y.val) (addExp C e t) (addExp C f u) := by
  obtain ⟨c,v,hc⟩:=addExpHead C e t
  obtain ⟨d,w,hd⟩:=addExpHead C f u
  rw [hc,hd]
  exact .exp h

#print axioms addExpLegal
#print axioms addExpMono
end
end OrdinalAnalysis.HereditaryGoodstein
