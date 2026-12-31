import Mathlib.SetTheory.Ordinal.Veblen

/-! Ordinary ordinal words of nonzero additive principals. This library is
independent of collapsing syntax. -/
set_option autoImplicit false
namespace ClassicalBuchholz
open Ordinal Order
open scoped Ordinal

abbrev Ord := Ordinal.{0}

def Principal (a : Ord) : Prop := 0 < a ∧ IsPrincipal (· + ·) a

def wordValue (l : List Ord) : Ord := l.foldr (· + ·) 0

def NormalWord (l : List Ord) : Prop :=
  l.Pairwise (fun a b => b ≤ a) ∧ ∀ p ∈ l, Principal p

@[simp] theorem wordValue_nil : wordValue []=0 := rfl
@[simp] theorem wordValue_cons (a : Ord) (l : List Ord) : wordValue (a::l)=a+wordValue l := rfl

theorem principal_pow (a : Ord) : Principal (ω ^ a) :=
  ⟨opow_pos _ omega0_pos,isPrincipal_add_omega0_opow _⟩

theorem principal_rep {a : Ord} (ha : Principal a) : ∃ e : Ord, ω ^ e=a := by
  rcases isPrincipal_add_iff_zero_or_omega0_opow.mp ha.2 with hz|⟨e,he⟩
  · exact False.elim (ha.1.ne' hz)
  · exact ⟨e,he⟩

theorem normal_tail {a : Ord} {l : List Ord} (h : NormalWord (a::l)) : NormalWord l :=
  ⟨h.1.of_cons,fun p hp => h.2 p (List.mem_cons_of_mem a hp)⟩

theorem normal_head {a : Ord} {l : List Ord} (h : NormalWord (a::l)) : Principal a :=
  h.2 _ (by simp)

theorem normal_head_bound {a : Ord} {l : List Ord} (h : NormalWord (a::l)) (p : Ord) (hp : p∈l) : p≤a :=
  (List.pairwise_cons.mp h.1).1 _ hp

theorem normal_cons {a : Ord} {l : List Ord} (h : Principal a) (hl : NormalWord l)
    (hb : ∀ p∈l, p≤a) : NormalWord (a::l) := by
  refine ⟨List.pairwise_cons.mpr ⟨hb,hl.1⟩,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact h
  · exact hl.2 _ hp

theorem component_le_value {l : List Ord} {p : Ord} (h : p∈l) : p≤wordValue l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [wordValue_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_self_add
    · exact (ih h).trans le_add_self

theorem word_lt_principal {l : List Ord} {q : Ord} (hq : Principal q)
    (h : ∀ p∈l, p<q) : wordValue l<q := by
  induction l with
  | nil => exact hq.1
  | cons p l ih =>
    exact hq.2 (h _ (by simp)) (ih (fun p hp => h p (by simp [hp])))

theorem normal_head_lt {a q : Ord} {l : List Ord} (hn : NormalWord (a::l))
    (hq : Principal q) (h : a<q) : wordValue (a::l)<q :=
  word_lt_principal hq (fun p hp => by
    rcases List.mem_cons.mp hp with rfl|hp
    · exact h
    · exact (normal_head_bound hn p hp).trans_lt h)

theorem normal_nonzero {a : Ord} {l : List Ord} (h : NormalWord (a::l)) :
    0<wordValue (a::l) := (normal_head h).1.trans_le (component_le_value (by simp))

/-- Every ordinary ordinal is a finite decreasing sum of nonzero additive
principal values. Uses the actual leading Cantor principal and subtraction. -/
theorem word_exists (a : Ord) : ∃ l, NormalWord l ∧ wordValue l=a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases ha : a=0
    · exact ⟨[],⟨List.Pairwise.nil,by simp⟩,ha.symm⟩
    let p : Ord := ω ^ log ω a
    have hp : p≤a := opow_log_le_self _ ha
    let r := a-p
    have hr : r<a := sub_omega0_opow_log_lt ha
    obtain ⟨l,hl,he⟩ := ih r hr
    refine ⟨p::l,normal_cons (principal_pow _) hl ?_,?_⟩
    · intro q hq
      obtain ⟨e,heq⟩ := principal_rep (hl.2 q hq)
      have hqa := (component_le_value hq).trans (he ▸ hr.le)
      rw [←heq] at hqa ⊢
      exact opow_le_opow_right omega0_pos ((opow_le_iff_le_log one_lt_omega0 ha).mp hqa)
    · rw [wordValue_cons,he]
      exact Ordinal.add_sub_cancel_of_le hp

/-- Normal principal words are unique. -/
theorem word_unique {l r : List Ord} (hl : NormalWord l) (hr : NormalWord r)
    (h : wordValue l=wordValue r) : l=r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact False.elim ((normal_nonzero hr).ne' h.symm)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim ((normal_nonzero hl).ne' h)
    | cons b r =>
      have hab : a=b := by
        rcases lt_trichotomy a b with hlt|he|hgt
        · have hlt' := (normal_head_lt hl (normal_head hr) hlt).trans_le
            (component_le_value (show b∈b::r by simp))
          exact False.elim (hlt'.ne h)
        · exact he
        · have hlt' := (normal_head_lt hr (normal_head hl) hgt).trans_le
            (component_le_value (show a∈a::l by simp))
          exact False.elim (hlt'.ne h.symm)
      subst b
      have hh : wordValue l=wordValue r := (isNormal_add_right a).strictMono.injective h
      rw [ih (normal_tail hl) (normal_tail hr) hh]

theorem principal_singleton {p : Ord} (h : Principal p) : NormalWord [p] :=
  normal_cons h ⟨List.Pairwise.nil,by simp⟩ (by simp)

theorem principal_word_unique {p : Ord} {l : List Ord} (h : Principal p)
    (hl : NormalWord l) (he : wordValue l=p) : l=[p] := by
  apply word_unique hl (principal_singleton h)
  simpa using he

theorem word_component_lt {l : List Ord} (hl : NormalWord l)
    (hns : ∀ p : Ord, l≠[p]) {p : Ord} (hp : p∈l) : p<wordValue l := by
  apply lt_of_le_of_ne (component_le_value hp)
  intro he
  exact hns p (principal_word_unique (hl.2 _ hp) hl he.symm)

#print axioms word_exists
#print axioms word_unique
end ClassicalBuchholz
