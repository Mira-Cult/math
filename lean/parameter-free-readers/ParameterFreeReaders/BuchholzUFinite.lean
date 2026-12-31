import ParameterFreeReaders.BuchholzRelativeOrder
import ParameterFreeReaders.BuchholzUTransport

/-! The same padding collapse restricts to each finite initial block
cut, with an explicit bound on all exposed and nested ordinary indices. -/
set_option autoImplicit false
universe u v
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz
variable {X : Type u} {Y : Type v}

private theorem bounded_append {m i : Nat} {a t : Term} (hi : i≤m) (ha : Bounded m a)
    (ht : Bounded m t) : Bounded m (appendPrincipal i a t) := by
  induction t with
  | zero => exact ⟨hi,ha,trivial⟩
  | cons j b t ib it =>
    simp only [appendPrincipal]
    split
    · exact ⟨hi,ha,trivial⟩
    · exact ⟨ht.1,ht.2.1,it ht.2.2⟩

private theorem expand_bounded {f : X→Term} {m n : Nat} (w : Word X)
    (hw : Bounds n w) (hn : n≤m) (h : ∀ x∈Support w, Bounded m (f x)) :
    Bounded m (expand f w) := by
  induction w with
  | zero => trivial
  | atom x t it =>
    exact ⟨Nat.zero_le _,h x (by simp [Support]),it hw (fun y hy=>h y (by simp [Support,hy]))⟩
  | pos i a t ia it =>
    exact ⟨Nat.le_trans hw.1.2 hn,ia hw.2.1 (fun x hx=>h x (by simp [Support,hx])),
      it hw.2.2 (fun x hx=>h x (by simp [Support,hx]))⟩

theorem pad_bounded {M : Nat} (l : Label argLT) (htag : l.tag≤M)
    (h : ∀ x∈l.support, Bounded M x.val) : Bounded M (pad l) := by
  have hn : l.n≤M := by
    unfold Label.tag at htag
    split at htag <;> omega
  have ha : Bounded M (arg l) := by
    unfold arg
    split
    · rename_i w hw
      apply expand_bounded w (bounds_of_legal _ (l.valid w hw)) hn
      simpa [Label.support,hw] using h
    · trivial
  have hmajor : Bounded M (major l) := ⟨htag,ha,trivial⟩
  have hmax : Bounded M (lambda l) := by
    rcases maxWord_mem (G 0 (major l)) with he|he
    · change lambda l=.zero at he
      rw [he]; trivial
    · exact bounded_G _ _ _ hmajor _ he
  exact bounded_append htag ha hmax

abbrev FiniteLabel (r : X→X→Prop) (N : Nat) := {l : Label r // l.n≤N}

structure FiniteCollapse (r : X→X→Prop) (N : Nat) where
  theta : FiniteLabel r N→X
  support_lt : ∀ l x, x∈l.val.support → r x (theta l)
  compare_lt : ∀ l m, l.val.before m.val → (∀ x∈l.val.support, r x (theta m)) → r (theta l) (theta m)

def finiteIndex (N : Nat) : Nat := 2*N+2

private def forget (M : Nat) (x : CutArg M) : PrincipalArg :=
  ⟨x.val,x.property.1⟩

private theorem forget_preserves (M : Nat) (a b : CutArg M) : cutLT a b → argLT (forget M a) (forget M b) := id

private def expandedLabel (N : Nat) (l : FiniteLabel (@cutLT (finiteIndex N)) N) : Label argLT :=
  mapLabel (r:=@cutLT (finiteIndex N)) (s:=argLT) (forget _) (forget_preserves _) l.val

private theorem expandedTag (N : Nat) (l : FiniteLabel (@cutLT (finiteIndex N)) N) :
    (expandedLabel N l).tag≤finiteIndex N := by
  unfold expandedLabel
  rw [mapLabel_tag (r:=@cutLT (finiteIndex N)) (s:=argLT) (forget _) (forget_preserves _) l.val]
  have h := l.property
  unfold finiteIndex Label.tag
  split <;> omega

private theorem expandedSupport (N : Nat) (l : FiniteLabel (@cutLT (finiteIndex N)) N)
    (x : PrincipalArg) (hx : x∈(expandedLabel N l).support) :
    Bounded (finiteIndex N) x.val := by
  unfold expandedLabel at hx
  rw [mapLabel_support (r:=@cutLT (finiteIndex N)) (s:=argLT) (forget _) (forget_preserves _) l.val] at hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact y.property.2

def finiteUpper (N : Nat) : FiniteCollapse (@cutLT (finiteIndex N)) N where
  theta l := ⟨pad (expandedLabel N l),pad_legal _,pad_bounded _ (expandedTag N l) (expandedSupport N l)⟩
  support_lt l x hx := by
    apply support_pad (expandedLabel N l) (forget _ x)
    unfold expandedLabel
    rw [mapLabel_support (r:=@cutLT (finiteIndex N)) (s:=argLT) (forget _) (forget_preserves _) l.val]
    exact List.mem_map_of_mem hx
  compare_lt l m h hs := by
    apply pad_cmp (mapLabel_before (r:=@cutLT (finiteIndex N)) (s:=argLT) (forget _) (forget_preserves _) h)
    intro x hx
    change x∈(expandedLabel N l).support at hx
    unfold expandedLabel at hx
    rw [mapLabel_support (r:=@cutLT (finiteIndex N)) (s:=argLT) (forget _) (forget_preserves _) l.val] at hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hs y hy

variable {r : X→X→Prop} {s : Y→Y→Prop}
def finiteTransport {N : Nat} (C : FiniteCollapse r N) (f : X→Y) (g : Y→X)
    (fg : ∀ y, f (g y)=y) (gf : ∀ x, g (f x)=x)
    (exactF : ∀ x y, r x y↔s (f x) (f y)) : FiniteCollapse s N := by
  have exactG : ∀ x y, s x y↔r (g x) (g y) := by
    intro x y; rw [exactF,fg,fg]
  let L : FiniteLabel s N→FiniteLabel r N := fun l=>
    ⟨mapLabel g (fun x y h=>(exactG x y).mp h) l.val,l.property⟩
  refine ⟨fun l=>f (C.theta (L l)),?_,?_⟩
  · intro l x hx
    have gh : g x∈(L l).val.support := by
      change g x∈(mapLabel g (fun a b h=>(exactG a b).mp h) l.val).support
      rw [mapLabel_support]
      exact List.mem_map_of_mem hx
    have h := (exactF _ _).mp (C.support_lt _ _ gh)
    rwa [fg] at h
  · intro l m hl hs
    have mapped : (L l).val.before (L m).val :=
      mapLabel_before g (fun x y h=>(exactG x y).mp h) hl
    apply (exactF _ _).mp
    apply C.compare_lt _ _ mapped
    intro x hx
    change x∈(mapLabel g (fun a b h=>(exactG a b).mp h) l.val).support at hx
    rw [mapLabel_support] at hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have h := (exactG _ _).mp (hs y hy)
    rwa [gf] at h

#print axioms pad_bounded
#print axioms finiteUpper
#print axioms finiteTransport
end ParameterFreeReaders.Buchholz.Relative
