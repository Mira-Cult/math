import FiniteOrderAnalysis.Internal.ApertureDiagramFields

/-! At ceiling k the slot sorts 1,…,k−1 (zero-based) cover exactly
the admitted positive sorts. Store a whole model-indexed sequence
of slots with one variable of each same sort. -/
namespace Aperture.Names.Mixed
open Bridge Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {s : SortTy}
  {Y : Type} {a : Y → Assign.Map}

def axis : Nat → SortTy
  | 0 => .nat
  | j+1 => .set (axis j)

theorem axisLevel (j : Nat) : (axis j).level = j := by
  induction j <;> simp_all [axis,SortTy.level]

abbrev Keys (k : Nat) := Fin (k-1)
abbrev Slots (k : Nat) := Vec (k-1)
abbrev signature (k : Nat) (j : Keys k) := axis j.val

theorem fits (j : Keys k) : (signature k j).level+1 < k := by
  rw [signature,axisLevel]
  omega

def Read (M : Henkin k) (G : Slots k) (i : NumTm) (A : Slots k) :=
  ∀ j, Row M (signature k j) (G j) i (A j)

def Cons (M : Henkin k) (G A H : Slots k) :=
  ∀ j, Push M (signature k j) (G j) (A j) (H j)

theorem reading (M : Henkin k) (G : Slots k) (i : NumTm) : ∃ A, Read M G i A :=
  bundle (R := fun j A => Row M (signature k j) (G j) i A)
    (fun j => read M (fits j) (G j) i)

theorem Read.unique {G A B : Slots k} {i : NumTm} (u : Read M G i A) (v : Read M G i B) :
    ∀ j, Same M (.set (signature k j)) (A j) (B j) :=
  fun j => Row.unique (fits j) (u j) (v j)

theorem fillAll (M : Henkin k) (g : 2 ≤ k) (A : Slots k) : ∃ G, ∀ i, Read M G i A := by
  obtain ⟨G,h⟩ := bundle (R := fun j G => ∀ i, Row M (signature k j) G i (A j))
    (fun j => constant M g (fits j) (A j))
  exact ⟨G,fun i j => h j i⟩

theorem extend (M : Henkin k) (g : 2 ≤ k) (G A : Slots k) : ∃ H, Cons M G A H :=
  bundle (R := fun j H => Push M (signature k j) (G j) (A j) H)
    (fun j => push M g (fits j) (G j) (A j))

theorem Cons.here {G A H : Slots k} (h : Cons M G A H) : Read M H .zero A :=
  fun j => (h j).1

theorem Cons.there {G A H : Slots k} (h : Cons M G A H) (i : NumTm) (B : Slots k) :
    Read M H i.succ B ↔ Read M G i B :=
  forall_congr' fun j => (h j).2 i (B j)

theorem Form.read (M : Henkin k) {G A : Y → Slots k} {i : Y → NumTm}
    (u : Fields a (signature k) G) (v : Atom a .nat i) (w : Fields a (signature k) A) :
    Form M a (fun y => Read M (G y) (i y) (A y)) :=
  Form.finite (F := fun j y => Row M (signature k j) (G y j) (i y) (A y j))
    (fun j => Form.row M (fits j) (u j) v (w j))

theorem Form.push (M : Henkin k) (r : s.level+1 < k)
    {G A H : Y → Nat} (u : Atom a (.set s) G) (v : Atom a (.set s) A) (w : Atom a (.set s) H) :
    Form M a (fun y => Push M s (G y) (A y) (H y)) := by
  have n : SortTy.nat.level < k := by change 0 < k; omega
  refine Form.conj (Form.row M r w (.zero _) v) ?_
  refine Form.every (s := .nat) (F := fun i y =>
    ∀ B, Row M s (H y) i.succ B ↔ Row M s (G y) i B) n ?_
  refine Form.every (s := .set s) (a := ext .nat a) (F := fun B t =>
    Row M s (H t.2) t.1.succ B ↔ Row M s (G t.2) t.1 B) r ?_
  exact Form.iff (Form.row M r w.old.old (.old (Atom.next (.fresh _ _))) (.fresh _ _))
    (Form.row M r u.old.old (.old (.fresh _ _)) (.fresh _ _))

theorem Form.extend (M : Henkin k) {G A H : Y → Slots k}
    (u : Fields a (signature k) G) (v : Fields a (signature k) A)
    (w : Fields a (signature k) H) : Form M a (fun y => Cons M (G y) (A y) (H y)) :=
  Form.finite (F := fun j y => Push M (signature k j) (G y j) (A y j) (H y j))
    (fun j => Form.push M (fits j) (u j) (v j) (w j))

theorem Form.forSlots {F : Slots k → Y → Prop}
    (p : ∀ {Z : Type} {b : Z → Assign.Map} {j : Z → Y},
      Lift a b j → ∀ f, Fields b (signature k) f → Form M b (fun z => F (f z) (j z))) :
    Form M a (fun y => ∀ v, F v y) :=
  Form.allVec _ fits p

end Aperture.Names.Mixed

