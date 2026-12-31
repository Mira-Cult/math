import OrdinalAnalysisAdaptersBuchholzMathlib436.UBoundary
set_option autoImplicit false
universe u v
namespace ClassicalBuchholz.URemainder
open Ordinal Order Set
open ParameterFreeReaders.Buchholz.Relative
open ClassicalBuchholz.UBoundary

/-- Adjoin a free separator, then a tail of any finite-support labels.
No condition on the tail is needed for the prefix lower bound. -/
inductive Extended {X : Type u} (r : X→X→Prop) (Tail : Type v)
  | prefix (l : Label r)
  | separator
  | tail (t : Tail)

def Extended.support {X : Type u} {Tail : Type v} {r : X→X→Prop} (s : Tail→List X) :
    Extended r Tail→List X
  | .prefix l=>l.support
  | .separator=>[]
  | .tail t=>s t

def Extended.before {X : Type u} {Tail : Type v} {r : X→X→Prop} (less : Tail→Tail→Prop) :
    Extended r Tail→Extended r Tail→Prop
  | .prefix l,.prefix m=>l.before m
  | .prefix _,.separator | .prefix _,.tail _ | .separator,.tail _=>True
  | .tail t,.tail v=>less t v
  | _,_=>False

structure ExtendedCollapse {X : Type u} {Tail : Type v} (r : X→X→Prop)
    (s : Tail→List X) (less : Tail→Tail→Prop) where
  theta : Extended r Tail→X
  support_lt : ∀ l x, x∈l.support s → r x (theta l)
  compare_lt : ∀ l m, l.before less m → (∀ x∈l.support s, r x (theta m)) → r (theta l) (theta m)

noncomputable section
variable {o : Ord} {Tail : Type v}
variable {s : Tail→List (Set.Iio o)} {less : Tail→Tail→Prop}

def marker (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less) : Ord :=
  (C.theta .separator).val

def incl (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less)
    (x : Set.Iio (marker C)) : Set.Iio o :=
  ⟨x.val,(show x.val<marker C from x.property).trans (show marker C<o from (C.theta .separator).property)⟩

def push (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less)
    (l : Label (fun x y : Set.Iio (marker C)=>x.val<y.val)) :
    Extended (fun x y : Set.Iio o=>x.val<y.val) Tail :=
  .prefix (mapLabel (incl C) (fun _ _ h=>h) l)

theorem push_support (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less)
    (l : Label (fun x y : Set.Iio (marker C)=>x.val<y.val)) :
    (push C l).support s=l.support.map (incl C) := mapLabel_support _ _ _

theorem push_below (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less)
    (l : Label (fun x y : Set.Iio (marker C)=>x.val<y.val)) :
    (C.theta (push C l)).val<marker C := by
  apply C.compare_lt (push C l) .separator trivial
  intro x hx
  rw [push_support] at hx
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
  exact y.property

def prefixCollapse (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less) :
    Collapse (fun x y : Set.Iio (marker C)=>x.val<y.val) where
  theta l:=⟨(C.theta (push C l)).val,push_below C l⟩
  support_lt l x hx:= C.support_lt _ _ (by rw [push_support];exact List.mem_map_of_mem hx)
  compare_lt l m h hs:=by
    apply C.compare_lt (push C l) (push C m) (mapLabel_before _ _ h)
    intro x hx
    rw [push_support] at hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    exact hs y hy

theorem marker_lower (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less) :
    unionBenchmark≤marker C:=union_le_of_collapse (prefixCollapse C)

theorem marker_tail (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less) (t : Tail) :
    marker C<(C.theta (.tail t)).val :=
  C.compare_lt .separator (.tail t) trivial (by simp [Extended.support])

theorem tail_lower (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less) (t : Tail) :
    unionBenchmark<(C.theta (.tail t)).val :=
  (marker_lower C).trans_lt (marker_tail C t)

#print axioms prefixCollapse
#print axioms marker_lower
#print axioms tail_lower
end
end ClassicalBuchholz.URemainder
