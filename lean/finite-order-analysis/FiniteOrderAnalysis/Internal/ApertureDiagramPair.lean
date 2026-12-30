import FiniteOrderAnalysis.Internal.ApertureDiagramTests

/-! Cantor pairing in an arbitrary diagram, including all nonstandard diagonals. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
variable {x y z : Q B}

theorem lt_le_trans (p : x < y) (q : y ≤ z) : x < z := le_trans p q
theorem le_lt_trans (p : x ≤ y) (q : y < z) : x < z := le_trans (s_mono p) q
theorem lt_trans (p : x < y) (q : y < z) : x < z := lt_le_trans p (lt_le q)
theorem lt_s (p : x ≤ y) : x < S y := s_mono p
theorem le_of_lt_s (p : x < S y) : x ≤ y := s_cancel p

theorem add_le (p : x ≤ y) (z : Q B) : z+x ≤ z+y := by
  obtain ⟨a,rfl⟩ := p
  exact ⟨a,add_assoc _ _ _⟩

def tri (x : Q B) := one Code.triangle x
def encode (x y : Q B) := tri (x+y)+y
def first (x : Q B) := one Code.first x
def second (x : Q B) := one Code.second x

theorem Term.tri (u : Term a f) : Term a (fun y => Numerics.tri (f y)) :=
  Term.one Code.triangle u
theorem Term.encode (u : Term a f) (v : Term a g) :
    Term a (fun y => Numerics.encode (f y) (g y)) := ((u.add v).tri).add v
theorem Term.first (u : Term a f) : Term a (fun y => Numerics.first (f y)) :=
  Term.one Code.first u
theorem Term.second (u : Term a f) : Term a (fun y => Numerics.second (f y)) :=
  Term.one Code.second u

theorem evPair (x y : PR n) (xs : Args B n) :
    eval B (Code.pair x y) xs = encode (eval B x xs) (eval B y xs) := by
  rw [Code.pair,evAdd,evOne,evAdd]; rfl

@[simp] theorem tri_zero : tri (0 : Q B) = 0 := by
  rw [tri,one,Code.triangle,evBase,evZero]

theorem tri_s (x : Q B) : tri (S x)=S (tri x+x) := by
  rw [tri,one,Code.triangle,evStep,evInc,evAdd,evProj,evProj]; rfl

theorem triMono (p : x ≤ y) : tri x ≤ tri y := by
  obtain ⟨u,rfl⟩ := p
  refine inductionQ (P := fun i => tri x ≤ tri (x+i)) ?_ ?_ ?_ u
  · apply seenLe <;> apply Term.tri <;> num_expr
  · rw [add_zero]; exact le_refl _
  · intro i h
    rw [add_s,tri_s]
    exact le_trans h (le_trans (plusRight _ _) (le_s _))

theorem le_tri (x : Q B) : x ≤ tri x := by
  rcases split x with rfl|⟨u,rfl⟩
  · exact zero_le _
  · rw [tri_s]; exact s_mono (plusLeft _ _)

theorem first_le (x y : Q B) : x ≤ encode x y :=
  le_trans (plusRight x y) (le_trans (le_tri _) (plusRight _ _))
theorem second_le (x y : Q B) : y ≤ encode x y := plusLeft _ _

theorem strip (x y : Q B) : tri (x+y) ≤ encode x y ∧ encode x y < tri (S (x+y)) := by
  rw [tri_s]; exact ⟨plusRight _ _,lt_s (add_le (plusLeft _ _) _)⟩

theorem encode_lt {i j : Q B} (p : x+y<i+j) : encode x y < encode i j :=
  lt_le_trans (strip x y).2 (le_trans (triMono p) (strip i j).1)

theorem encode_inj {i j : Q B} (h : encode x y = encode i j) : x = i ∧ y = j := by
  rcases trichotomy (x+y) (i+j) with p|p|p
  · exact (lt_ne (encode_lt p) h).elim
  · unfold encode at h
    rw [p] at h
    obtain rfl := cancel_add h
    exact ⟨add_cancel p,rfl⟩
  · exact (lt_ne (encode_lt p) h.symm).elim

end
end Aperture.Names.Mixed.Numerics

