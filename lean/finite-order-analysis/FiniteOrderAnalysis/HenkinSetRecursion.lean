import FiniteOrderAnalysis.HenkinNumericRecursion

/-! Definable recursion through all internal natural numbers with rows
that are sets (rather than numbers). Each row may inspect the entire
previous history. The construction takes the union of all coherent finite
partial histories by comprehension; no selection of names or standardness
of the Henkin number sort is required. -/
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinSetRecursion
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure
open FiniteOrderAnalysis.HenkinNumericRecursion
noncomputable section
variable {B : Base}

/-- A uniform formula for the next membership bit at stage i, with
history H a real name. -/
def RowVisible (B : Base) (R : Nat → Q B → Q B → Prop) : Prop :=
  ∀ {Y : Type} {a : Y→Assign.Map} {H : Y→Nat} {i x : Y→Q B},
    Rich a → Atom a .real H → Term a i → Term a x →
      Form B.table a (fun y=>R (H y) (i y) (x y))

/-- The recurrence reads only strictly earlier rows. -/
def Local (B : Base) (R : Nat → Q B → Q B → Prop) : Prop :=
  ∀ H K i, (∀ j, j<i → ∀ x, VGraph B H j x ↔ VGraph B K j x) →
    ∀ x, R H i x ↔ R K i x

/-- All rows before the internal length n have the prescribed values. -/
def Prefix (B : Base) (R : Nat → Q B → Q B → Prop) (H : Nat) (n : Q B) : Prop :=
  ∀ i, i<n → ∀ x, VGraph B H i x ↔ R H i x

theorem prefixSeen {R : Nat → Q B → Q B → Prop} (v : RowVisible B R)
    {Y : Type} {a : Y→Assign.Map} {H : Y→Nat} {n : Y→Q B}
    (h : Rich a) (g : Atom a .real H) (nt : Term a n) :
    Form B.table a (fun y=>Prefix B R (H y) (n y)) := by
  apply allQ
  apply Form.arr (seenLt (Term.here B a) nt.old)
  apply allQ
  have i := Term.old (s:=.nat) (Term.here B a)
  have x := Term.here B (ext .nat a)
  have l := graphSeen g.old.old i x
  have r := v ((h.next _).next _) g.old.old i x
  exact (Form.conj (Form.arr l r) (Form.arr r l)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem extendPrefix {R : Nat → Q B → Q B → Prop} (v : RowVisible B R)
    (loc : Local B R) {G : Nat} {n : Q B} (h : Prefix B R G n) :
    ∃ H, Prefix B R H (S n) := by
  let V (i x : Q B) := (i<n ∧ VGraph B G i x) ∨ (i=n ∧ R G n x)
  have seen : BinaryVisible B V := by
    intro Y a i x rich it xt
    exact Form.disj (Form.conj (seenLt it (Term.fixed rich n)) (graphSeen (rich .real G) it xt))
      (Form.conj (same it (Term.fixed rich n))
        (v rich (rich .real G) (Term.fixed rich n) xt))
  obtain ⟨H,hH⟩ := buildGraph (B:=B) seen
  have old (i : Q B) (hi : i<n) (x : Q B) : VGraph B G i x ↔ VGraph B H i x := by
    rw [hH]
    constructor
    · intro h; exact Or.inl ⟨hi,h⟩
    · rintro (⟨_,hx⟩|⟨e,_⟩)
      · exact hx
      · exact (Numerics.not_lt (Numerics.le_refl _) (e ▸ hi)).elim
  refine ⟨H,?_⟩
  intro i hi x
  have le := le_of_lt_s hi
  rcases Numerics.trichotomy i n with l|e|g
  · rw [←old i l x,h i l x]
    exact loc G H i (fun j hj=>old j (Numerics.lt_trans hj l)) x
  · subst i
    have eq : VGraph B H n x ↔ R G n x := by
      rw [hH]
      constructor
      · rintro (⟨h,_⟩|⟨_,h⟩)
        · exact (Numerics.not_lt (Numerics.le_refl _) h).elim
        · exact h
      · exact fun h=>Or.inr ⟨rfl,h⟩
    exact eq.trans (loc G H n old x)
  · exact (Numerics.not_lt le g).elim

theorem prefixTotal {R : Nat → Q B → Q B → Prop} (v : RowVisible B R)
    (loc : Local B R) : ∀ n, ∃ H, Prefix B R H n := by
  apply inductionQ
  · refine Form.some (s:=.real) (a:=ext .nat base) (F:=fun H y=>Prefix B R H (lit B y.1)) B.enough ?_
    exact prefixSeen v ((root.next _).next _) (.fresh _ _) (Term.here B base).old
  · exact ⟨0,fun i h=> (no_lt_zero i h).elim⟩
  · rintro n ⟨H,h⟩
    exact extendPrefix v loc h

theorem prefixAgreement {R : Nat → Q B → Q B → Prop} (loc : Local B R)
    {G H : Nat} {n m : Q B} (g : Prefix B R G n) (h : Prefix B R H m) :
    ∀ i, i<n → i<m → ∀ x, VGraph B G i x ↔ VGraph B H i x := by
  let bad (i : Q B) := i<n ∧ i<m ∧ ∃ x, ¬(VGraph B G i x ↔ VGraph B H i x)
  have seen : Predicate B bad := by
    refine Form.conj (seenLt (Term.here B base) (Term.fixed (root.next _) n)) ?_
    refine Form.conj (seenLt (Term.here B base) (Term.fixed (root.next _) m)) ?_
    apply someQ
    have it := Term.old (s:=.nat) (Term.here B base)
    have xt := Term.here B (ext .nat base)
    have rich := (root.next .nat).next .nat
    have a := graphSeen (rich .real G) it xt
    have b := graphSeen (rich .real H) it xt
    exact ((Form.conj (Form.arr a b) (Form.arr b a)).iffOf
      (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)).neg
  intro i hi hj x
  apply Classical.byContradiction
  intro e
  obtain ⟨j,⟨jn,jm,t,ht⟩,jmin⟩ := leastQ seen ⟨i,hi,hj,x,e⟩
  have ag (l : Q B) (hl : l<j) (w : Q B) : VGraph B G l w ↔ VGraph B H l w := by
    apply Classical.byContradiction
    intro hh
    exact jmin l hl ⟨Numerics.lt_trans hl jn,Numerics.lt_trans hl jm,w,hh⟩
  exact ht ((g j jn t).trans ((loc G H j ag t).trans (h j jm t).symm))

/-- Actual internal recursion along ω. For an ω+1 recursion the next
row is subsequently obtained by one more comprehension from the
entire history produced here. -/
theorem setRecursion {R : Nat → Q B → Q B → Prop} (v : RowVisible B R)
    (loc : Local B R) :
    ∃ G, ∀ i x, VGraph B G i x ↔ R G i x := by
  let V (i x : Q B) := ∃ H, Prefix B R H (S i) ∧ VGraph B H i x
  have seen : BinaryVisible B V := by
    intro Y a i x rich it xt
    refine Form.some (s:=.real) (F:=fun H y=>Prefix B R H (S (i y)) ∧ VGraph B H (i y) (x y)) B.enough ?_
    exact Form.conj (prefixSeen v (rich.next _) (.fresh _ _) (Term.next it.old))
      (graphSeen (.fresh _ _) it.old xt.old)
  obtain ⟨G,e⟩ := buildGraph (B:=B) seen
  refine ⟨G,?_⟩
  intro i x
  obtain ⟨H,h⟩ := prefixTotal v loc (S i)
  have agree (j : Q B) (hj : j<S i) (t : Q B) : VGraph B G j t ↔ VGraph B H j t := by
    constructor
    · intro hG
      obtain ⟨K,k,kgt⟩ := (e j t).mp hG
      exact (prefixAgreement loc k h j (Numerics.le_refl _) hj t).mp kgt
    · intro hH
      obtain ⟨K,k⟩ := prefixTotal v loc (S j)
      exact (e j t).mpr ⟨K,k,(prefixAgreement loc h k j hj (Numerics.le_refl _) t).mp hH⟩
  exact (agree i (Numerics.le_refl _) x).trans ((h i (Numerics.le_refl _) x).trans
    (loc H G i (fun j hj t=>(agree j (lt_s (lt_le hj)) t).symm) x))

#print axioms prefixTotal
#print axioms prefixAgreement
#print axioms setRecursion
end
end FiniteOrderAnalysis.HenkinSetRecursion
