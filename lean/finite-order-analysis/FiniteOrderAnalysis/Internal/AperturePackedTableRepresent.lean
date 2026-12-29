import FiniteOrderAnalysis.Internal.AperturePackedTablePacking

/-! A relation on the whole lower store and one number represented
by a new top-sort variable, with an exact, junk-free membership law. -/
namespace Aperture.Names.Mixed.PackedTables
open Z3Source Z3Source.Diagram
variable {k n : Nat} {M : Henkin k} {Y : Type} {a : Y → Assign.Map}
def VectorTest (M : Henkin k) (P : Vector n → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {f : Y → Vector n}, Rich a →
    Fields a (sorts n) f → Form M a (fun y => P (f y))

theorem VectorTest.change (g : n+1 < k) {G H : Vector n} {P : Vector n → Prop} (p : VectorTest M P) (e : ∀ i, Same M (.set (sorts n i)) (G i) (H i))
    (h : P G) : P H := by
  let mix (m : Nat) : Vector n := fun i => if i.val < m then H i else G i
  have b (m : Nat) (v : m ≤ n+1) : P (mix m) := by
    induction m with
    | zero => simpa [mix] using h
    | succ m ih =>
      let j : Fin (n+1) := ⟨m,v⟩
      let w (z : Nat) : Vector n := fun i => if i = j then z else mix m i
      have u : Test M (.set (sorts n j)) (fun z => P (w z)) := by
        apply p (a := ext (.set (sorts n j)) base) (f := fun y => w y.1) (root.next _)
        intro i
        by_cases t : i = j
        · subst i; simp only [w,ite_true]; exact .fresh _ _
        · simp only [w,ite_eq_right t]; exact .old (.fixed (.set (sorts n i)) _)
      have l : w (G j) = mix m := by
        funext i
        by_cases t : i = j
        · subst i; simp [w,mix,j]
        · simp [w,t]
      have r : w (H j) = mix (m+1) := by
        funext i
        by_cases t : i = j
        · subst i; simp [w,mix,j]
        · have ne : i.val ≠ m := fun z => t (Fin.ext z)
          simp only [w,ite_eq_right t,mix,show i.val < m+1 ↔ i.val < m by omega]
      rw [←r]
      apply Test.subst (admissible g j) u (e j)
      rw [l]; exact ih (Nat.le_of_succ_le v)
  have endEq : mix (n+1) = H := by funext i; simp [mix]
  rw [←endEq]; exact b _ (Nat.le_refl _)


abbrev Relation (n : Nat) := Vector n → NumTm → Prop
abbrev top (n : Nat) := SortTy.set (axis n)

def Regular (M : Henkin k) (P : Relation n) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {G : Y → Vector n} {x : Y → NumTm}, Rich a →
    Fields a (sorts n) G → Atom a .nat x → Form M a (fun y => P (G y) (x y))

def Graph (M : Henkin k) (P : Relation n) (c : Nat) (x : NumTm) :=
  ∃ G, Packed M n G c ∧ P G x

def Hold (M : Henkin k) (R : Nat) (G : Vector n) (x : NumTm) :=
  ∃ c, Packed M n G c ∧ Fiber M (top n) R c x

def Defines (M : Henkin k) (P : Relation n) (R : Nat) :=
  ∀ t, Member M (top n) t R ↔ ∃ c x, Tag M (top n) c x t ∧ Graph M P c x

theorem topLevel (n : Nat) : (top n).level = n+1 := by
  rw [top,SortTy.level,axisLevel]

theorem uniformGraph {P : Relation n} (g : n+1 < k) (v : Regular M P) :
    Uniform M (top n) (Graph M P) := by
  intro Y a c x p u w
  have b := Form.allVec (sorts n) (admissible g) (M := M) (a := a)
    (F := fun G y => ¬(Packed M n G (c y) ∧ P G (x y))) (by
      intro Z b j l f h
      exact (Form.conj (shownPacked g h (l u)) (v (l.rich p) h (l w))).neg)
  exact b.neg.iffOf fun _ => Classical.not_forall_not

theorem existsDefines {P : Relation n} (g : n+2 < k) (v : Regular M P) :
    ∃ R, Defines M P R := by
  have t : (top n).level+1 < k := by rw [topLevel]; exact g
  obtain ⟨R,p⟩ := (Uniform.image (uniformGraph (Nat.lt_of_succ_lt g) v)
    (by omega) (Nat.lt_of_succ_lt t)).comprehension t
  exact ⟨R,p⟩

theorem interpret {P : Relation n} (g : n+2 < k) (v : Regular M P) {R : Nat}
    (h : Defines M P R) (G : Vector n) (x : NumTm) :
    Hold M R G x ↔ P G x := by
  have t : (top n).level < k := by rw [topLevel]; omega
  have m := Nat.lt_of_succ_lt g
  constructor
  · rintro ⟨c,e,a,l,p⟩
    obtain ⟨b,y,q,w⟩ := (h a).mp p
    obtain ⟨u,z⟩ := Tag.inj (by omega) t q l
    obtain ⟨D,d,r⟩ := Uniform.rewrite (uniformGraph m v) (by omega) t u z w
    have w' : VectorTest M (fun H => P H x) := fun p h => v p h (p .nat _)
    exact VectorTest.change (P := fun H => P H x) m w' (decodePacked m d e) r
  · intro p
    obtain ⟨c,e⟩ := existsPacked M m G
    obtain ⟨a,l⟩ := tagExists M (by omega) t c x
    exact ⟨c,e,a,l,(h a).mpr ⟨c,x,l,G,e,p⟩⟩

end Aperture.Names.Mixed.PackedTables
