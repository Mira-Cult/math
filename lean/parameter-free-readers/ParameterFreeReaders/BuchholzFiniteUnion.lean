import ParameterFreeReaders.BuchholzCuts

/-! The union of conventional finite-index countable cuts. Its carrier
is all legal words strictly below the first uncountable marker D₁0,
allowing arbitrary finite indices in arguments. -/
namespace ParameterFreeReaders.Buchholz

def CountableWord (t : Term) : Prop := Legal t ∧ LT t (D 1 .zero)

abbrev CountableTerm := {t : Term // CountableWord t}

def maxIndex : Term → Nat
  | .zero => 0
  | .cons i a t => max i (max (maxIndex a) (maxIndex t))

theorem bounded_mono (t : Term) {i j : Nat} (h : i≤j) :
    Bounded i t → Bounded j t := by
  induction t with
  | zero => exact id
  | cons k a t ia it =>
    intro ht
    exact ⟨Nat.le_trans ht.1 h,ia ht.2.1,it ht.2.2⟩

theorem maxIndex_bounded (t : Term) : Bounded (maxIndex t) t := by
  induction t with
  | zero => trivial
  | cons i a t ia it =>
    exact ⟨Nat.le_max_left _ _,bounded_mono a (by simp [maxIndex]; omega) ia,
      bounded_mono t (by simp [maxIndex]; omega) it⟩

theorem head_zero {i a t} (h : LT (.cons i a t) (D 1 .zero)) : i=0 := by
  change LT (.cons i a t) (.cons 1 .zero .zero) at h
  cases h with
  | index h => omega
  | arg h => cases h
  | tail h => cases h

def freshMarker (m : Nat) : Term := D 0 (D (m+1) .zero)

theorem freshMarker_countable (m : Nat) : CountableWord (freshMarker m) :=
  ⟨cut_legal (m+1) 1,.index (by decide)⟩

theorem freshMarker_mono {m n : Nat} (h : m<n) :
    LT (freshMarker m) (freshMarker n) :=
  .arg (.index (by omega))

theorem countable_fresh_cofinal {t : Term} (ht : CountableWord t) :
    ∃ m, 0<m ∧ LT t (freshMarker m) := by
  cases t with
  | zero => exact ⟨1,by decide,.zero⟩
  | cons i a t =>
    have he := head_zero ht.2
    subst i
    let m := maxIndex a + 1
    have hbounded := bounded_mono a (Nat.le_succ _) (maxIndex_bounded a)
    obtain ⟨k,hk,hkt⟩ := towerCofinal m a hbounded
    exact ⟨m,by omega, trans (.arg hkt) (collapsedTowerBelow m k)⟩

theorem fresh_below_countable (m : Nat) {t : Term}
    (h : Legal t ∧ LT t (freshMarker m)) : CountableWord t :=
  ⟨h.1,trans h.2 (freshMarker_countable m).2⟩

theorem countableWF : WellFounded (fun x y : CountableTerm => LT x.val y.val) := by
  have lift (m : Nat) (t : FreshCut m)
      (ha : Acc (fun x y : FreshCut m => LT x.val y.val) t) :
      Acc (fun x y : CountableTerm => LT x.val y.val)
        ⟨t.val,fresh_below_countable m t.property⟩ := by
    induction ha with
    | intro t hp ih =>
      constructor
      intro u hu
      let v : FreshCut m := ⟨u.val,u.property.1,trans hu t.property.2⟩
      exact ih v hu
  constructor
  intro t
  obtain ⟨m,hm,h⟩ := countable_fresh_cofinal t.property
  exact lift m ⟨t.val,t.property.1,h⟩ ((freshCutWF m hm).apply _)

/-- First and second order of finite-index limits are both realized by
actual terms, not an enumeration of proof certificates. -/
theorem fresh_sequence (m : Nat) :
    (∀ k, Legal (D 0 (B m k))) ∧
    (∀ k, LT (D 0 (B m k)) (freshMarker m)) ∧
    (∀ k l, k<l → LT (D 0 (B m k)) (D 0 (B m l))) ∧
    (∀ t, Legal t → LT t (freshMarker m) → ∃ k, LT t (D 0 (B m k))) :=
  ⟨cut_legal m,collapsedTowerBelow m,fun _ _ h => .arg (B_mono h),
    fun _ ht hl => by obtain ⟨k,_,hk⟩ := collapsedTowerCofinal m ht hl; exact ⟨k,hk⟩⟩

/-- Append the least principal, never changing a nonempty head. -/
def appendOne : Term → Term
  | .zero => D 0 .zero
  | .cons i a t => .cons i a (appendOne t)

theorem appendOne_gt (t : Term) : LT t (appendOne t) := by
  induction t with
  | zero => exact .zero
  | cons i a t _ ih => exact .tail ih

theorem zero_principal_le (i : Nat) (a : Term) :
    headLE i a (D 0 .zero) := by
  change 0<i ∨ (0=i ∧ (LT .zero a ∨ .zero=a))
  cases i with
  | zero =>
    right
    refine ⟨rfl,?_⟩
    cases a with
    | zero => exact Or.inr rfl
    | cons => exact Or.inl .zero
  | succ i => exact Or.inl (by omega)

theorem appendOne_legal (t : Term) (h : Legal t) : Legal (appendOne t) := by
  induction t with
  | zero => exact cut_legal 0 0
  | cons i a t ia it =>
    refine ⟨h.1,it h.2.1,h.2.2.1,?_⟩
    cases t with
    | zero => exact zero_principal_le i a
    | cons j b t => exact h.2.2.2

theorem appendOne_countable {t : Term} (h : CountableWord t) :
    CountableWord (appendOne t) := by
  refine ⟨appendOne_legal _ h.1,?_⟩
  cases t with
  | zero => exact .index (by decide)
  | cons i a t => exact .index (by have := head_zero h.2; omega)

/-- A nonzero word is a limit exactly when its last principal is not
the least principal. This is a literal syntactic test. -/
def limitWord : Term → Bool
  | .zero => false
  | .cons i a .zero => !(i==0 && a==.zero)
  | .cons _ _ (.cons j b t) => limitWord (.cons j b t)

theorem limitWord_nonzero {t : Term} (h : limitWord t=true) : t≠.zero := by
  rintro rfl
  cases h

theorem one_below_limit {t : Term} (h : limitWord t=true) :
    LT (D 0 .zero) t := by
  cases t with
  | zero => cases h
  | cons i a t =>
    cases i with
    | succ i => exact .index (by omega)
    | zero =>
      cases a with
      | cons i a u => exact .arg .zero
      | zero =>
        cases t with
        | zero => cases h
        | cons i a t => exact .tail .zero

theorem appendOne_below_limit {u t : Term} (h : LT u t) (hl : limitWord t=true) :
    LT (appendOne u) t := by
  induction h with
  | zero => exact one_below_limit hl
  | index h => exact .index h
  | arg h => exact .arg h
  | @tail i a u t h ih =>
    cases t with
    | zero => cases h
    | cons j b t => exact .tail (ih hl)

theorem legal_of_appendOne (a : Term) (h : Legal (appendOne a)) : Legal a := by
  induction a with
  | zero => trivial
  | cons i a t ia it =>
    refine ⟨h.1,it h.2.1,h.2.2.1,?_⟩
    cases t with
    | zero => trivial
    | cons j b t => exact h.2.2.2

theorem not_limit_predecessor (t : Term) (h : limitWord t=false) :
    t=.zero ∨ ∃ a, appendOne a=t := by
  induction t with
  | zero => exact Or.inl rfl
  | cons i a t ia it =>
    right
    cases t with
    | zero =>
      simp only [limitWord,Bool.not_eq_false',Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.zero,rfl⟩
    | cons j b t =>
      rcases it h with h|⟨u,hu⟩
      · cases h
      · exact ⟨.cons i a u,congrArg (Term.cons i a) hu⟩

theorem appendOne_no_between (a u : Term) (h : LT u (appendOne a)) :
    u=a ∨ LT u a := by
  induction a generalizing u with
  | zero =>
    change LT u (.cons 0 .zero .zero) at h
    cases h with
    | zero => exact Or.inl rfl
    | index h => omega
    | arg h => cases h
    | tail h => cases h
  | cons i a t ia it =>
    change LT u (.cons i a (appendOne t)) at h
    cases h with
    | zero => exact Or.inr .zero
    | index h => exact Or.inr (.index h)
    | arg h => exact Or.inr (.arg h)
    | tail h =>
      rcases it _ h with h|h
      · exact Or.inl (congrArg (Term.cons i a) h)
      · exact Or.inr (.tail h)

theorem limitWord_exact {t : Term} (ht : CountableWord t) :
    limitWord t=true ↔ t≠.zero ∧
      ∀ u, CountableWord u → LT u t → ∃ v, CountableWord v ∧ LT u v ∧ LT v t := by
  constructor
  · intro h
    exact ⟨limitWord_nonzero h,fun u hu hut =>
      ⟨appendOne u,appendOne_countable hu,appendOne_gt _,appendOne_below_limit hut h⟩⟩
  · rintro ⟨hn,h⟩
    cases hl : limitWord t
    · rcases not_limit_predecessor t hl with h0|⟨a,ha⟩
      · exact False.elim (hn h0)
      · have ha' : LT a t := ha ▸ appendOne_gt a
        have hcount : CountableWord a := ⟨legal_of_appendOne a (ha ▸ ht.1),trans ha' ht.2⟩
        obtain ⟨v,hv,hav,hvt⟩ := h a hcount ha'
        rw [←ha] at hvt
        rcases appendOne_no_between a v hvt with e|hva
        · exact False.elim (irrefl _ (e ▸ hav))
        · exact False.elim (irrefl _ (trans hav hva))
    · rfl

#print axioms limitWord_exact
#print axioms countableWF
#print axioms countable_fresh_cofinal
#print axioms fresh_sequence
end ParameterFreeReaders.Buchholz
