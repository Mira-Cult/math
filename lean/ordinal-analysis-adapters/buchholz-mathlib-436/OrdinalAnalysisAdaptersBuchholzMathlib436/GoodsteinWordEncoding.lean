import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinMultiplicities
set_option autoImplicit false
namespace OrdinalAnalysis.HereditaryGoodstein
open Ordinal Set ParameterFreeReaders.Buchholz.Relative
noncomputable section
variable {o : Ordinal.{0}} (C : GCollapse o)
attribute [local instance] Classical.propDecidable
-- lexical exponent representing a principal, with data variables below positive principals
def highExp (a : Tree (Set.Iio o)) : Tree (Set.Iio o) := wrap (reserve C) (wrap (reserve C) a)
def wordEnc : Word (Set.Iio o)→Tree (Set.Iio o)
  | .zero=>.nil
  | .atom x t=>addExp C (wrap x .nil) (wordEnc t)
  | .pos _ a t=>addExp C (highExp C (wordEnc a)) (wordEnc t)
def nodesW : Word (Set.Iio o)→Nat
  | .zero=>1
  | .atom _ t=>nodesW t+1
  | .pos _ a t=>nodesW a+nodesW t+1
theorem nodesPos (w : Word (Set.Iio o)) : 0<nodesW w := by cases w <;> simp [nodesW]
end
end OrdinalAnalysis.HereditaryGoodstein

namespace OrdinalAnalysis.HereditaryGoodstein
open Ordinal Set ParameterFreeReaders.Buchholz.Relative
noncomputable section
variable {o : Ordinal.{0}} (C : GCollapse o)
attribute [local instance] Classical.propDecidable

theorem atomAtMost (x : Set.Iio o) (t : Word (Set.Iio o))
    (h : tailBelow (fun x y : Set.Iio o => x.val<y.val) (.atom x .zero) t) :
    AtMost (wrap x .nil) (wordEnc C t) := by
  cases t with
  | zero=>trivial
  | atom y u=>
    obtain ⟨c,v,hv⟩:=addExpHead C (wrap y .nil) (wordEnc C u)
    change AtMost (wrap x .nil) (addExp C (wrap y .nil) (wordEnc C u))
    rw [hv]
    rcases h with h|h|h
    · cases h
    · cases h;exact .inl rfl
    · change ParameterFreeReaders.Buchholz.Relative.Before _ (.atom y .zero) (.atom x .zero) at h
      cases h with
      | atom h=>exact .inr (.coeff h)
      | atomTail h=>cases h
  | pos i a u=>
    rcases h with h|h|h
    · cases h
    · cases h
    · cases h

theorem posAtMost (i : Nat) (a t : Word (Set.Iio o))
    (h : ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o => x.val<y.val) (.pos i a t))
    (ih : ∀ x y : Word (Set.Iio o), nodesW x+nodesW y<nodesW (.pos i a t) →
      ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o => x.val<y.val) x →
      ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o => x.val<y.val) y →
      ParameterFreeReaders.Buchholz.Relative.Before (fun x y : Set.Iio o => x.val<y.val) x y →
      Before (fun x y : Set.Iio o => x.val<y.val) (wordEnc C x) (wordEnc C y)) :
    AtMost (highExp C (wordEnc C a)) (wordEnc C t) := by
  have ht:=h.2.2.2.2
  cases t with
  | zero=>trivial
  | atom y u=>
    obtain ⟨c,v,hv⟩:=addExpHead C (wrap y .nil) (wordEnc C u)
    change AtMost _ (addExp C _ _)
    rw [hv]
    exact .inr (.exp (.nil _ _ _))
  | pos j b u=>
    obtain ⟨c,v,hv⟩:=addExpHead C (highExp C (wordEnc C b)) (wordEnc C u)
    change AtMost _ (addExp C _ _)
    rw [hv]
    rcases ht with ht|ht|ht
    · cases ht
    · injection ht with e e';rw [e'];exact .inl rfl
    · change ParameterFreeReaders.Buchholz.Relative.Before _ (.pos j b .zero) (.pos i a .zero) at ht
      cases ht with
      | index ht=>have h1:=h.1;have h2:=h.2.2.1.1;omega
      | arg ht=>
        exact .inr (.exp (.exp (ih b a (by simp [nodesW];omega) h.2.2.1.2.1 h.2.1 ht)))
      | tail ht=>cases ht

theorem wordEncBefore {w u : Word (Set.Iio o)}
    (hw : ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o => x.val<y.val) w)
    (hu : ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o => x.val<y.val) u)
    (h : ParameterFreeReaders.Buchholz.Relative.Before (fun x y : Set.Iio o => x.val<y.val) w u) :
    Before (fun x y : Set.Iio o => x.val<y.val) (wordEnc C w) (wordEnc C u) := by
  have aux : ∀ k (w u : Word (Set.Iio o)),nodesW w+nodesW u≤k →
      ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o => x.val<y.val) w →
      ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o => x.val<y.val) u →
      ParameterFreeReaders.Buchholz.Relative.Before (fun x y : Set.Iio o => x.val<y.val) w u →
      Before (fun x y : Set.Iio o => x.val<y.val) (wordEnc C w) (wordEnc C u) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih=>
      intro w u hk hw hu h
      cases h with
      | @zeroAtom x t=>
        obtain ⟨c,v,he⟩:=addExpHead C (wrap x .nil) (wordEnc C t)
        change Before _ .nil (addExp C _ _)
        rw [he];exact .nil _ _ _
      | @zeroPos i a t=>
        obtain ⟨c,v,he⟩:=addExpHead C (highExp C (wordEnc C a)) (wordEnc C t)
        change Before _ .nil (addExp C _ _)
        rw [he];exact .nil _ _ _
      | atom h=>exact addExpDifferent C (.coeff h)
      | atomPos=>exact addExpDifferent C (.exp (.nil _ _ _))
      | index h=>have h1:=hw.1;have h2:=hu.1;omega
      | @arg i a b t u h=>
        have hk':nodesW a+nodesW b<k:=by simp [nodesW] at hk;omega
        exact addExpDifferent C (.exp (.exp (ih _ hk' a b le_rfl hw.2.1 hu.2.1 h)))
      | @atomTail x t u h=>
        have hk':nodesW t+nodesW u<k:=by simp [nodesW] at hk;omega
        exact addExpMono C (atomAtMost C x t hw.2) (atomAtMost C x u hu.2)
          (ih _ hk' _ _ le_rfl hw.1 hu.1 h)
      | @tail i a t u h=>
        have hk':nodesW t+nodesW u<k:=by simp [nodesW] at hk;omega
        have hat:=posAtMost C i a t hw (fun x y hxy el er hb=>ih _ (by have hp:=nodesPos (.pos i a u);omega) _ _ le_rfl el er hb)
        have hau:=posAtMost C i a u hu (fun x y hxy el er hb=>ih _ (by have hp:=nodesPos (.pos i a t);omega) _ _ le_rfl el er hb)
        exact addExpMono C hat hau (ih _ hk' _ _ le_rfl hw.2.2.1 hu.2.2.1 h)
  exact aux _ _ _ le_rfl hw hu h

theorem wordEncLegal {w : Word (Set.Iio o)}
    (hw : ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o => x.val<y.val) w) :
    Legal (fun x y : Set.Iio o => x.val<y.val) (wordEnc C w) := by
  induction w with
  | zero=>exact .nil
  | atom x t ih=>exact addExpLegal C (wrapLegal _ .nil) (ih hw.1) (atomAtMost C x t hw.2)
  | pos i a t ia it=>
    exact addExpLegal C (wrapLegal _ (wrapLegal _ (ia hw.2.1))) (it hw.2.2.1)
      (posAtMost C i a t hw (fun _ _ _=>wordEncBefore C))

#print axioms wordEncBefore
#print axioms wordEncLegal
end
end OrdinalAnalysis.HereditaryGoodstein
