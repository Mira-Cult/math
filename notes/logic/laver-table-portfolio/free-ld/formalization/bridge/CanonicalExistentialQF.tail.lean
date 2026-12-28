namespace C1ExistentialTransfer
open C1ColoredComparison C1Canonical
universe u v
inductive QF (κ : Type u) where
  | eq (a b : ColoredTree κ)
  | bot
  | neg (a : QF κ)
  | and (a b : QF κ)
  | or (a b : QF κ)
  | imp (a b : QF κ)
def QF.holds {κ : Type u} {A : Type v} (op : A → A → A) (g : κ → A) : QF κ → Prop
  | .eq a b => a.eval op g = b.eval op g
  | .bot => False
  | .neg a => ¬ a.holds op g
  | .and a b => a.holds op g ∧ b.holds op g
  | .or a b => a.holds op g ∨ b.holds op g
  | .imp a b => a.holds op g → b.holds op g
abbrev DNF (κ : Type u) := List (List (Literal κ))
def DNF.holds {κ : Type u} {A : Type v} (op : A → A → A) (g : κ → A) (d : DNF κ) : Prop :=
  ∃ ls ∈ d, ∀ l ∈ ls, Holds op g l
def DNF.join (a b : DNF κ) : DNF κ :=
  a.flatMap (fun x => b.map (fun y => x ++ y))
theorem DNF.holds_append {A : Type v} (op : A → A → A) (g : κ → A) (a b : DNF κ) :
    DNF.holds op g (a ++ b : DNF κ) ↔ DNF.holds op g a ∨ DNF.holds op g b := by
  constructor
  · rintro ⟨ls,hl,ht⟩
    rcases List.mem_append.mp hl with ha | hb
    · exact Or.inl ⟨ls,ha,ht⟩
    · exact Or.inr ⟨ls,hb,ht⟩
  · rintro (⟨ls,hl,ht⟩ | ⟨ls,hl,ht⟩)
    · exact ⟨ls,List.mem_append.mpr (Or.inl hl),ht⟩
    · exact ⟨ls,List.mem_append.mpr (Or.inr hl),ht⟩
theorem DNF.holds_join {A : Type v} (op : A → A → A) (g : κ → A) (a b : DNF κ) :
    DNF.holds op g (a.join b) ↔ DNF.holds op g a ∧ DNF.holds op g b := by
  constructor
  · rintro ⟨ls,hl,hh⟩
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact ⟨⟨x,hx,fun l hl => hh l (List.mem_append.mpr (Or.inl hl))⟩,
      ⟨y,hy,fun l hl => hh l (List.mem_append.mpr (Or.inr hl))⟩⟩
  · rintro ⟨⟨x,hx,hhx⟩,⟨y,hy,hhy⟩⟩
    refine ⟨x++y,List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,?_⟩
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact hhx l h
    · exact hhy l h
def QF.dnf : QF κ → Bool → DNF κ
  | .eq a b, p => [[⟨a,b,p⟩]]
  | .bot, true => []
  | .bot, false => [[]]
  | .neg a, p => a.dnf (!p)
  | .and a b, true => (a.dnf true).join (b.dnf true)
  | .and a b, false => a.dnf false ++ b.dnf false
  | .or a b, true => a.dnf true ++ b.dnf true
  | .or a b, false => (a.dnf false).join (b.dnf false)
  | .imp a b, true => a.dnf false ++ b.dnf true
  | .imp a b, false => (a.dnf true).join (b.dnf false)
theorem QF.dnf_correct {A : Type v} (op : A → A → A) (g : κ → A) (q : QF κ) (p : Bool) :
    DNF.holds op g (q.dnf p) ↔ (if p then q.holds op g else ¬ q.holds op g) := by
  classical
  induction q generalizing p with
  | eq a b =>
    cases p <;> simp [QF.dnf,DNF.holds,Holds,QF.holds]
  | bot => cases p <;> simp [QF.dnf,DNF.holds,QF.holds]
  | neg a ih =>
    cases p <;> simp [QF.dnf,QF.holds,ih]
  | and a b ha hb =>
    cases p <;> simp [QF.dnf,QF.holds,DNF.holds_join,DNF.holds_append,ha,hb] <;>
      by_cases h : a.holds op g <;> simp [h]
  | or a b ha hb =>
    cases p <;> simp [QF.dnf,QF.holds,DNF.holds_join,DNF.holds_append,ha,hb]
  | imp a b ha hb =>
    cases p <;> simp [QF.dnf,QF.holds,DNF.holds_join,DNF.holds_append,ha,hb] <;>
      by_cases h : a.holds op g <;> simp [h]
end C1ExistentialTransfer

namespace LaverTools.FiniteLD.Doubling
open C1ExistentialTransfer C1Canonical
theorem canonical_nat_exists_qf_iff (h : LT) {κ : Type} (q : QF κ) :
    (∃ g : κ → Free Nat, q.holds mul g) ↔ (∃ g : κ → FreeLD, q.holds freeMul g) := by
  have hm (g : κ → Free Nat) := QF.dnf_correct mul g q true
  have hf (g : κ → FreeLD) := QF.dnf_correct freeMul g q true
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨g',hg'⟩ := (canonical_nat_dnf_iff h (q.dnf true)).mp ⟨g,(hm g).mpr (by simpa using hg)⟩
    exact ⟨g',by simpa using (hf g').mp hg'⟩
  · rintro ⟨g,hg⟩
    obtain ⟨g',hg'⟩ := (canonical_nat_dnf_iff h (q.dnf true)).mpr ⟨g,(hf g).mpr (by simpa using hg)⟩
    exact ⟨g',by simpa using (hm g').mp hg'⟩
#print axioms QF.dnf_correct
#print axioms canonical_nat_exists_qf_iff
end LaverTools.FiniteLD.Doubling

