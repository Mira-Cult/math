import LaverEmbeddingPeriods.TraceGlue

/-! Elementary images of ordinal arguments. Inclusion is the ambient
comparison; Foundation and pure formula transfer supply the facts that
are special to ordinals. -/
set_option autoImplicit false
namespace LaverCopy.SetImage

universe u
variable {V : Type u} {m : V → V → Prop} {a b c S T : V} {F : V → V}

theorem incl {m : V → V → Prop} (a : V) : Sub m a a := fun _ h => h
theorem incl_trans (ab : Sub m a b) (bc : Sub m b c) : Sub m a c :=
  fun _ hz => bc _ (ab _ hz)
theorem incl_eq (ext : Ext m) (ab : Sub m a b) (ba : Sub m b a) : a=b :=
  ext a b (fun z => ⟨ab z,ba z⟩)

theorem no_self (wf : WellFounded m) (x : V) : ¬m x x := by
  induction x using wf.induction with
  | h x ih => exact fun bad => ih _ bad bad

def Ordinal (m : V → V → Prop) (a : V) : Prop :=
  Transitive m a ∧ ∀ x, m x a → Transitive m x ∧
    ∀ z, m z a → x = z ∨ m x z ∨ m z x

theorem Ordinal.child (o : Ordinal m a) (ba : m b a) : Ordinal m b := by
  refine ⟨(o.2 _ ba).1,?_⟩
  intro x xb
  have r := o.2 _ (o.1 _ ba _ xb)
  exact ⟨r.1,fun z zb => r.2 _ (o.1 _ ba _ zb)⟩

/-- If a is not included in b, the least omitted member of a is
exactly the intersection. The proof selects no unbounded family. -/
theorem Ordinal.boundary (oa : Ordinal m a) (tb : Transitive m b)
    (wf : WellFounded m) (miss : ¬ Sub m a b) :
    ∃ q, m q a ∧ ¬m q b ∧ ∀ z, m z q ↔ m z a ∧ m z b := by
  have down : ∀ x, m x a → ¬m x b → ∃ q, m q a ∧ ¬m q b ∧ Sub m q b := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro xa xb
      by_cases s : Sub m x b
      · exact ⟨x,xa,xb,s⟩
      · obtain ⟨y,h⟩ := Classical.not_forall.mp s
        have yx : m y x := Classical.byContradiction (fun n => h (fun e => False.elim (n e)))
        exact ih _ yx (oa.1 _ xa _ yx) (fun e => h (fun _ => e))
  obtain ⟨x,h⟩ := Classical.not_forall.mp miss
  have xa : m x a := Classical.byContradiction (fun n => h (fun e => False.elim (n e)))
  obtain ⟨q,qa,qb,sub⟩ := down _ xa (fun e => h (fun _ => e))
  refine ⟨q,qa,qb,fun z => ⟨fun zq => ⟨oa.1 _ qa _ zq,sub _ zq⟩,?_⟩⟩
  rintro ⟨za,zb⟩
  rcases (oa.2 _ za).2 _ qa with eq|zq|qz
  · exact False.elim (qb (eq ▸ zb))
  · exact zq
  · exact False.elim (qb (tb _ zb _ qz))

theorem Ordinal.sub_or_lt (oa : Ordinal m a) (ob : Ordinal m b)
    (wf : WellFounded m) (ext : Ext m) : Sub m a b ∨ m b a := by
  by_cases ab : Sub m a b
  · exact Or.inl ab
  obtain ⟨x,xa,xb,cut⟩ := oa.boundary ob.1 wf ab
  have ba : Sub m b a := by
    apply Classical.byContradiction
    intro n
    obtain ⟨y,yb,_,other⟩ := ob.boundary oa.1 wf n
    have xy : x = y := ext _ _ (fun z => by rw [cut,other, and_comm])
    exact xb (xy.symm ▸ yb)
  have eq : x=b := ext _ _ (fun z => (cut z).trans ⟨fun h => h.2,fun h => ⟨ba _ h,h⟩⟩)
  exact Or.inr (eq ▸ xa)

theorem Ordinal.sub_cases (oa : Ordinal m a) (ob : Ordinal m b)
    (wf : WellFounded m) (ext : Ext m) (ab : Sub m a b) : b=a ∨ m a b := by
  rcases ob.sub_or_lt oa wf ext with ba|lt
  · exact Or.inl (incl_eq ext ba ab)
  · exact Or.inr lt

def transF (i : Nat) : Form :=
  .all (.imp (.mem 0 (i+1)) (inc 0 (i+1)))

def ordF : Form :=
  .and (transF 0)
    (.all (.imp (.mem 0 1) (.and (transF 0)
      (.all (.imp (.mem 0 2) (.or (.eq 1 0) (.or (.mem 1 0) (.mem 0 1))))))))

theorem trans_code (tr : Transitive m S) (σ : Nat → V) (i : Nat) (aS : m (σ i) S) :
    Sat m S σ (transF i) ↔ Transitive m (σ i) := by
  change (∀ x, m x S → m x (σ i) → Sat m S (push x σ) (inc 0 (i+1))) ↔ _
  constructor
  · intro h x xa
    have xs := tr _ aS _ xa
    exact (inc_code tr (push x σ) 0 (i+1) xs).mp (h _ xs xa)
  · intro h x xs xa
    exact (inc_code tr (push x σ) 0 (i+1) xs).mpr (h x xa)

theorem ord_code (tr : Transitive m S) (σ : Nat → V) (aS : m (σ 0) S) :
    Sat m S σ ordF ↔ Ordinal m (σ 0) := by
  change (Sat m S σ (transF 0) ∧ ∀ x, m x S → m x (σ 0) →
    Sat m S (push x σ) (transF 0) ∧
    ∀ y, m y S → m y (σ 0) → x=y ∨ m x y ∨ m y x) ↔ _
  rw [trans_code tr _ _ aS]
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t,?_⟩
    intro x xa
    have xs := tr _ aS _ xa
    obtain ⟨u,v⟩ := h x xs xa
    exact ⟨(trans_code tr (push x σ) 0 xs).mp u, fun y ya => v y (tr _ aS _ ya) ya⟩
  · rintro ⟨t,h⟩
    refine ⟨t,?_⟩
    intro x xs xa
    obtain ⟨u,v⟩ := h x xa
    exact ⟨(trans_code tr (push x σ) 0 xs).mpr u, fun y _ => v y⟩

theorem Elementary.ordinal (E : Elementary m S T F) (src : Transitive m S)
    (tgt : Transitive m T) (aS : m a S) (o : Ordinal m a) : Ordinal m (F a) := by
  have e := (E.2 ordF (fun _ => a) (fun _ => aS)).mp
      ((ord_code src (fun _ => a) aS).mpr o)
  exact (ord_code tgt (fun _ => F a) (E.1 _ aS)).mp e

theorem Elementary.rise (E : Elementary m S T F)
    (src : Transitive m S) (tgt : Transitive m T)
    (wf : WellFounded m) (ext : Ext m) (aS : m a S) (o : Ordinal m a) :
    F a = a ∨ m a (F a) := by
  induction a using wf.induction with
  | h a ih =>
    have out := E.ordinal src tgt aS o
    apply o.sub_cases out wf ext
    intro b ba
    have bS := src _ aS _ ba
    have moved := (E.member bS aS).mp ba
    rcases ih _ ba bS (o.child ba) with eq|lt
    · rw [eq] at moved; exact moved
    · exact out.1 _ moved _ lt

#check Elementary.rise
#print axioms Elementary.rise

end LaverCopy.SetImage
