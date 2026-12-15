import NearPackedCut

namespace NearTrailingXR
open Z2LexicalBM4Shadow NearPackedCut

/-- 2 = X (advance to the next leftward parent gap), 3 = R (an
    occurrence of the current parent). Reading starts with gap zero. -/
def parentTrace (col gap : Nat) : List Nat → List Nat
  | [] => []
  | a::w =>
    if a=2 then parentTrace col (gap+1) w
    else if a=3 then (col-gap)::parentTrace col gap w
    else parentTrace col gap w

def rightPad (col : Nat) (w : List Nat) : List Nat :=
  w ++ List.replicate (col-w.count 2) 2

theorem traceOnlyX (col gap k : Nat) :
    parentTrace col gap (List.replicate k 2) = [] := by
  induction k generalizing gap with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,parentTrace,ih]

/-- Raw order and multiplicities of all parent occurrences are unchanged,
    not merely the last one or the set of endpoints. -/
theorem trailing (col gap : Nat) (w : List Nat) (k : Nat) :
    parentTrace col gap (w ++ List.replicate k 2) = parentTrace col gap w := by
  induction w generalizing gap with
  | nil => exact traceOnlyX col gap k
  | cons a w ih =>
    by_cases x : a=2
    · simp [parentTrace,x,ih]
    · by_cases r : a=3 <;> simp [parentTrace,x,r,ih]

theorem padded (col gap : Nat) (w : List Nat) :
    parentTrace col gap (rightPad col w) = parentTrace col gap w :=
  trailing col gap w _

/-- Equality per column of the exact ordered parent occurrences. -/
def Encodes (A : Matrix) (W : Nat → List Nat) : Prop :=
  ∀ i < A.length, ∀ row, (parentTrace i 0 (W i))[row]? = parent A row i

/-- Keep the actual numeric witness A. The physical words are not used to
    invent numeric digit values or a new source reachability proof. -/
theorem Encodes.trimRight {A : Matrix} {short full : Nat → List Nat}
    (cut : ∀ i<A.length, ∃ k, full i = short i ++ List.replicate k 2)
    (rep : Encodes A full) : Encodes A short := by
  intro i hi r
  obtain ⟨k,h⟩ := cut i hi
  simpa [h,trailing] using rep i hi r

theorem Encodes.padRight {A : Matrix} {W : Nat → List Nat} (rep : Encodes A W) :
    Encodes A (fun i => rightPad i (W i)) := by
  intro i hi r
  simpa only [padded] using rep i hi r

def readParent (W : Nat → List Nat) (r i : Nat) : Option Nat :=
  (parentTrace i 0 (W i))[r]?

/-- Follow actual ancestor pointers at a fixed matrix row, rather than
    confusing a column's row-ordered parent occurrences with this chain. -/
theorem sameAncestors {A : Matrix} {W : Nat → List Nat} (rep : Encodes A W)
    (r z fuel : Nat) (within : z<A.length) :
    ancestors (readParent W r) z fuel = ancestors (parent A r) z fuel := by
  induction fuel generalizing z with
  | zero => rfl
  | succ n ih =>
    have eq : readParent W r z = parent A r z := rep z within r
    simp only [ancestors,eq]
    split
    next h => rfl
    next i h =>
      have lt := (Z2LexicalBM4ShadowTotal.parent_spec h).1
      rw [ih i (Nat.lt_trans lt within)]

theorem trimPreservesAncestors {A : Matrix} {short full : Nat → List Nat}
    (cut : ∀ i<A.length, ∃ k, full i = short i ++ List.replicate k 2)
    (rep : Encodes A full) (r z fuel : Nat) (within : z<A.length) :
    ancestors (readParent short r) z fuel = ancestors (parent A r) z fuel :=
  sameAncestors (rep.trimRight cut) r z fuel within

def tapeTop (W : Nat → List Nat) (z H : Nat) : Option Pivot := do
  let row ← greatestBelow (fun k => (readParent W k z).isSome) H
  let binder ← readParent W row z
  pure ⟨row,binder⟩

private theorem greatestBelowCongr {p q : Nat → Bool} {n : Nat}
    (eq : ∀ k<n, p k=q k) : greatestBelow p n = greatestBelow q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [greatestBelow,eq n (by omega)]
    rw [ih (fun k hk => eq k (by omega))]

theorem sameTop {A : Matrix} {W : Nat → List Nat} (rep : Encodes A W)
    {z H : Nat} {col : List Nat} (atCol : A[z]?=some col) (height : col.length=H) :
    tapeTop W z H=topAt A z := by
  have zz := (List.getElem?_eq_some_iff.mp atCol).1
  have eq (r : Nat) : readParent W r z=parent A r z := rep z zz r
  simp [tapeTop,topAt,atCol,height,eq]

/-- The packed cut chooses its one actual growth step using the genuine
    parent's existence. A trimmed chart supplies that test without
    changing the retained matrix witness. -/
theorem packedGrowFromTrimmed {A B : Matrix} {k H : Nat} {W V : Nat → List Nat} {tail : List Nat}
    (pops : DropRun A k B) (above : 2<B.length)
    (full : Encodes B W)
    (cut : ∀ i<B.length, ∃ n, W i= V i ++ List.replicate n 2)
    (atTail : B[B.length-1]?=some tail) (height : tail.length=H)
    (found : tapeTop V (B.length-1) H ≠ none) :
    NextLeg A (k+1) (expand B 1) := by
  have top := sameTop (full.trimRight cut) atTail height
  exact .grow pops above (top ▸ found)

theorem packedPopGuardFromTrimmed {A : Matrix} {H : Nat} {W V : Nat → List Nat} {tail : List Nat}
    (full : Encodes A W)
    (cut : ∀ i<A.length, ∃ n, W i= V i ++ List.replicate n 2)
    (atTail : A[A.length-1]?=some tail) (height : tail.length=H) :
    tapeTop V (A.length-1) H = none ↔ topAt A (A.length-1)=none := by
  rw [sameTop (full.trimRight cut) atTail height]

-- Removing an internal X would silently redirect the two parents.
example : parentTrace 2 0 [2,2,3,3] ≠ parentTrace 2 0 [2,3,3] := by decide

#print axioms trailing
#print axioms trimPreservesAncestors
#print axioms packedGrowFromTrimmed
end NearTrailingXR
