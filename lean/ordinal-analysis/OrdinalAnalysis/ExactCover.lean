import Std

/-! Rank comparison for possibly varying child sets. Article 1,
Proposition 4.3: exact residual labels are precisely labels with local
cofinal child coverage. Unlike a fixed branching type, the relation has
no phantom edges at a leaf or at an invalid digit. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Cover
universe u v w

/-- Induction over the left tree defines rank comparison with the
successor inside the supremum. It is a proposition, not an executable
rank oracle. -/
noncomputable def LeRank {A : Type u} {B : Type v}
    (r : A → A → Prop) (s : B → B → Prop) (wf : WellFounded r)
    (a : A) (b : B) : Prop :=
  wf.fix (C := fun _ => B → Prop)
    (fun a rec b => ∀ (a' : A) (h : r a' a), ∃ b', s b' b ∧ rec a' h b') a b

variable {A : Type u} {B : Type v} {C : Type w}
variable {r : A → A → Prop} {s : B → B → Prop} {t : C → C → Prop}
variable {wr : WellFounded r} {ws : WellFounded s}

theorem unfoldLe {a : A} {b : B} :
    LeRank r s wr a b ↔ ∀ a', r a' a →
      ∃ b', s b' b ∧ LeRank r s wr a' b' := by
  unfold LeRank
  rw [WellFounded.fix_eq]

theorem rankRefl (a : A) : LeRank r r wr a a := by
  induction a using wr.induction with
  | h a ih =>
    apply unfoldLe.mpr
    intro a' h
    exact ⟨a',h,ih a' h⟩

theorem rankTrans {a : A} {b : B} {c : C}
    (x : LeRank r s wr a b) (y : LeRank s t ws b c) :
    LeRank r t wr a c := by
  induction a using wr.induction generalizing b c with
  | h a ih =>
    apply unfoldLe.mpr
    intro a' h
    obtain ⟨b',hb,h1⟩ := unfoldLe.mp x a' h
    obtain ⟨c',hc,h2⟩ := unfoldLe.mp y b' hb
    exact ⟨c',hc,ih a' h h1 h2⟩

/-- A decreasing map into an order gives the upper rank bound. -/
theorem labelUpper (label : A → B)
    (drops : ∀ {x y}, r x y → s (label x) (label y)) (a : A) :
    LeRank r s wr a (label a) := by
  induction a using wr.induction with
  | h a ih =>
    apply unfoldLe.mpr
    intro a' h
    exact ⟨label a',drops h,ih _ h⟩

/-- In a transitive order, a strictly smaller point cannot have rank
at least that of a bigger point. -/
theorem noReverseRank {a b : A} (small : r b a) :
    ¬ LeRank r r wr a b := by
  induction b using wr.induction generalizing a with
  | h b ih =>
    intro bad
    obtain ⟨b',hb,rel⟩ := unfoldLe.mp bad b small
    exact ih b' hb hb rel

def BelowOrEqual {D : Type} (d : D → D → Prop) (a b : D) := a = b ∨ d a b

/-- Ordinary rank comparison and comparison of positions coincide
in a strict linear well-order. -/
theorem orderRank (trans : ∀ {x y z : A}, r x y → r y z → r x z)
    (total : ∀ x y : A, x = y ∨ r x y ∨ r y x) {a b : A} :
    LeRank r r wr a b ↔ a = b ∨ r a b := by
  constructor
  · intro h
    rcases total a b with eq | ab | ba
    · exact Or.inl eq
    · exact Or.inr ab
    · exact False.elim (noReverseRank ba h)
  · rintro (rfl|ab)
    · exact rankRefl _
    · apply unfoldLe.mpr
      intro a' h
      exact ⟨a',trans h ab,rankRefl _⟩

section Cover
variable {D : Type} (d : D → D → Prop) (wd : WellFounded d)
variable (chain : ∀ {x y z : D}, d x y → d y z → d x z)
variable (total : ∀ x y : D, x = y ∨ d x y ∨ d y x)
variable (label : A → D)
variable (drops : ∀ {x y}, r x y → d (label x) (label y))

def Exact : Prop := ∀ a : A,
  LeRank r d wr a (label a) ∧ LeRank d r wd (label a) a

def Local : Prop := ∀ a : A, ∀ b, d b (label a) →
  ∃ child, r child a ∧ BelowOrEqual d b (label child)

include chain total drops in
theorem exactToLocal (h : Exact d wd label (r:=r) (wr:=wr)) :
    Local d label (r:=r) := by
  intro a b small
  obtain ⟨child,hc,sim⟩ := unfoldLe.mp (h a).2 b small
  have ub := labelUpper (wr:=wr) label drops child
  have combined := rankTrans sim ub
  exact ⟨child,hc,(orderRank (wr:=wd) chain total).mp combined⟩

include chain drops in
theorem localToExact (h : Local d label (r:=r)) :
    Exact d wd label (r:=r) (wr:=wr) := by
  have lower (b : D) : ∀ a : A, BelowOrEqual d b (label a) →
      LeRank d r wd b a := by
    induction b using wd.induction with
    | h b ih =>
      intro a le
      apply unfoldLe.mpr
      intro c sm
      have smaller : d c (label a) := by
        rcases le with eq | lt
        · exact eq ▸ sm
        · exact chain sm lt
      obtain ⟨child,childOk,le'⟩ := h a c smaller
      exact ⟨child,childOk,ih c sm child le'⟩
  exact fun a => ⟨labelUpper (wr:=wr) label drops a,lower _ a (Or.inl rfl)⟩

include chain total drops in
theorem exactIffLocal : Exact d wd label (r:=r) (wr:=wr) ↔ Local d label (r:=r) :=
  ⟨exactToLocal d wd chain total label drops,localToExact d wd chain label drops⟩
end Cover

#print axioms rankTrans
#print axioms orderRank
#print axioms exactIffLocal
end OrdinalProperties.Cover
