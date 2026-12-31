import ParameterFreeReaders.BuchholzULower
set_option autoImplicit false
universe u v
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz
variable {X : Type u} {Y : Type v}
variable {r : X→X→Prop} {s : Y→Y→Prop}

/-- Relabel each actual opaque atom, with no new labels. -/
def mapLabel (f : X→Y) (h : ∀ a b, r a b→s (f a) (f b)) (l : Label r) : Label s where
  n := l.n
  positive := l.positive
  data := l.data.map (map f)
  valid a ha := by
    cases e : l.data with
    | none => rw [e] at ha; cases ha
    | some w =>
      rw [e] at ha
      have eq : map f w=a := by simpa using ha
      rw [←eq]
      exact map_legal h w (l.valid w e)

theorem mapLabel_tag (f : X→Y) (h : ∀ a b, r a b→s (f a) (f b)) (l : Label r) :
    (mapLabel f h l).tag=l.tag := by
  cases e : l.data <;> simp [Label.tag,mapLabel,e]

theorem mapLabel_support (f : X→Y) (h : ∀ a b, r a b→s (f a) (f b)) (l : Label r) :
    (mapLabel f h l).support=l.support.map f := by
  cases e : l.data <;> simp [Label.support,mapLabel,e,map_support]

theorem mapLabel_before (f : X→Y) (h : ∀ a b, r a b→s (f a) (f b))
    {l m : Label r} (hl : l.before m) : (mapLabel f h l).before (mapLabel f h m) := by
  rcases hl with hl|⟨hn,a,b,ha,hb,hl⟩
  · exact Or.inl (by rwa [mapLabel_tag,mapLabel_tag])
  · exact Or.inr ⟨hn,map f a,map f b,by simp [mapLabel,ha],by simp [mapLabel,hb],map_before f h hl⟩

/-- An isomorphism of the collapse carriers transports both actual
Bachmann--Howard inequalities with the exact support images. -/
def transport (C : Collapse r) (f : X→Y) (g : Y→X)
    (fg : ∀ y, f (g y)=y) (gf : ∀ x, g (f x)=x)
    (exactF : ∀ x y, r x y↔s (f x) (f y)) : Collapse s := by
  have exactG : ∀ x y, s x y↔r (g x) (g y) := by
    intro x y
    rw [exactF,fg,fg]
  let L := mapLabel g (fun x y h=>(exactG x y).mp h)
  refine ⟨fun l=>f (C.theta (L l)),?_,?_⟩
  · intro l x hx
    have gh : g x∈(L l).support := by
      rw [mapLabel_support]
      exact List.mem_map_of_mem hx
    have h := (exactF _ _).mp (C.support_lt _ _ gh)
    rwa [fg] at h
  · intro l m hl hs
    have mapped := mapLabel_before g (fun x y h=>(exactG x y).mp h) hl
    apply (exactF _ _).mp
    apply C.compare_lt _ _ mapped
    intro x hx
    change x∈(mapLabel g _ l).support at hx
    rw [mapLabel_support] at hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have h := (exactG _ _).mp (hs y hy)
    rwa [gf] at h

private theorem bounded_G (m j : Nat) (t : Term) (ht : Bounded m t) :
    ∀ q∈G j t, Bounded m q := by
  induction t with
  | zero => simp [G]
  | cons i a t ia it =>
    intro q hq
    simp only [G,List.mem_append] at hq
    rcases hq with hq|hq
    · split at hq
      · simp at hq
      · rcases List.mem_cons.mp hq with rfl|hq
        · exact ht.2.1
        · exact ia ht.2.1 _ hq
    · exact it ht.2.2 _ hq

private theorem bound_G_empty {m j : Nat} (h : m<j) (t : Term) (ht : Bounded m t) :
    G j t=[] := by
  induction t with
  | zero => rfl
  | cons i a t ia it => simp [G,Nat.lt_of_le_of_lt ht.1 h,it ht.2.2]

private theorem bounded_lt_fresh {m : Nat} {t a : Term} (h : Bounded m t) :
    LT t (D (m+1) a) := by
  cases t with
  | zero => exact .zero
  | cons j b t => exact .index (Nat.lt_of_le_of_lt h.1 (Nat.lt_succ_self _))

/-- The paper's Q_n → L_{n+1} map, with the actual high principal
and full ordinary generator legality. -/
def freshArg (m : Nat) (t : Term) (ht : Buchholz.Legal t) (hb : Bounded m t) : CutArg (m+1) := by
  let p := D (m+1) t
  have hp : Buchholz.Legal p := by
    refine ⟨ht,trivial,?_,trivial⟩
    have e := bound_G_empty (Nat.lt_succ_self m) t hb
    simp [O,e]
  refine ⟨p,⟨hp,trivial,?_,trivial⟩,?_⟩
  · intro q hq
    simp only [p,D,G,Nat.not_lt_zero,ite_false,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|hq
    · exact bounded_lt_fresh hb
    · exact bounded_lt_fresh (bounded_G _ _ _ hb _ hq)
  · exact ⟨Nat.le_refl _,bounded_mono _ (Nat.le_succ _) hb,trivial⟩

theorem freshArg_strict {m : Nat} {t u : Term} {ht : Buchholz.Legal t} {hu : Buchholz.Legal u}
    {bt : Bounded m t} {bu : Bounded m u} (h : LT t u) :
    cutLT (freshArg m t ht bt) (freshArg m u hu bu) := LT.arg h

#print axioms transport
#print axioms freshArg
#print axioms freshArg_strict
end ParameterFreeReaders.Buchholz.Relative
