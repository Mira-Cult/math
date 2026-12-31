import OrdinalAnalysisExamples.Comparison

/-!
Search terms · computable copy | order embedding | enumeration stages |
finite blocks | positions of labels | decoding a presentation

This file treats the finite part of D_C. The root uses one new greatest
element. The position is calculated relative to an entry-time function.
The order and the assignment of codes to nodes have no such parameter.
-/

set_option autoImplicit false
set_option warningAsError true

namespace OrdinalProperties.Blocks

/-- The pair is the position within the block and its witnessing stage.
A missing pair denotes the final point of the block. -/
structure Code where
  block : Nat
  slot : Option (Nat × Nat)
  deriving DecidableEq, Repr

def legal (h : Hit) (x : Code) : Prop :=
  match x.slot with
  | none => True
  | some (j,t) => if j ≤ x.block then t = 0 else j ≤ t ∧ h x.block t = true

def smaller : Option (Nat × Nat) → Option (Nat × Nat) → Prop
  | none, _ => False
  | some _, none => True
  | some u, some v => u.1 < v.1

def before (x y : Code) : Prop :=
  x.block < y.block ∨ x.block = y.block ∧ smaller x.slot y.slot

def cell (n t j : Nat) : Code :=
  ⟨n, some (j, if j ≤ n then 0 else t)⟩

def code (h : Hit) : Node → Code
  | .root => ⟨0, none⟩
  | .first n => ⟨n, none⟩
  | .tail n t j => cell n t (work h n t - j)

variable {h : Hit}

/-- The root is handled separately. Its stored component is a legal dummy. -/
theorem codeLegal (h : Hit) (x : Node) : legal h (code h x) := by
  cases x with
  | root | first => trivial
  | tail n t j =>
    by_cases le : work h n t - j ≤ n
    · simp [code, cell, legal, le]
    · have hit : h n t = true := by
        by_cases hn : h n t = true
        · exact hn
        · by_cases eq : t = n <;> simp [work,hn,eq] at le
      have := work_le h n t
      simp [code, cell, legal, le, hit]
      omega

theorem codeDrops {x y : Node} (e : Edge h x y) (ne : x ≠ .root) :
    before (code h y) (code h x) := by
  cases e with
  | ask => contradiction
  | reply => exact Or.inr ⟨rfl, trivial⟩
  | tick => simp [before, code, cell, smaller]; omega

/-- Restrict an embedding of the extended order to its finite part.
Strict preservation alone suffices. -/
structure Increasing (h : Hit) where
  image : Code → Nat
  preserves : ∀ x y, legal h x → legal h y → before x y → image x < image y

def Increasing.standard (f : Increasing h) : Labelling h where
  label x := f.image (code h x)
  drops e ne := f.preserves _ _ (codeLegal h _) (codeLegal h _) (codeDrops e ne)

theorem embeddingDecides (f : Increasing h) (n : Nat) :
    occurred h n (f.standard.bound.value n) = true ↔ ∃ t, h n t = true :=
  f.standard.bound.decides n

/-- Where the nth block starts in the ordinary naturals. -/
def start (w : Times h) : Nat → Nat
  | 0 => 0
  | n+1 => start w n + w.bound.value n + 2

theorem startNext (w : Times h) (n : Nat) :
    start w (n+1) = start w n + w.bound.value n + 2 := rfl

def offset (w : Times h) (n : Nat) : Option (Nat × Nat) → Nat
  | none => w.bound.value n + 1
  | some (j,_) => j

def position (w : Times h) (x : Code) := start w x.block + offset w x.block x.slot

theorem advance (w : Times h) {m n : Nat} (le : m ≤ n) :
    start w m + (n - m) ≤ start w n := by
  induction le with
  | refl => omega
  | step a ih => rw [startNext]; omega

theorem room (w : Times h) {x : Code} (ok : legal h x) :
    offset w x.block x.slot ≤ w.bound.value x.block + 1 := by
  rcases x with ⟨n,_|⟨j,t⟩⟩
  · exact Nat.le_refl _
  · change j ≤ max n (w.time n) + 1
    simp only [legal] at ok
    split at ok
    · omega
    · have := w.found n t ok.2; omega

theorem between (w : Times h) {x : Code} (ok : legal h x) :
    start w x.block ≤ position w x ∧ position w x < start w (x.block+1) := by
  have := room w ok
  rw [position, startNext]
  omega

theorem separates (w : Times h) {x y : Code} (a : legal h x) (b : legal h y)
    (lt : x.block < y.block) : position w x < position w y := by
  change x.block + 1 ≤ y.block at lt
  have := advance w lt
  have := between w a
  have := between w b
  omega

theorem point (w : Times h) {n j t : Nat} (ok : legal h ⟨n, some (j,t)⟩) :
    j ≤ w.bound.value n ∧ t = (if j ≤ n then 0 else w.time n) := by
  change j ≤ max n (w.time n) ∧ _
  simp only [legal] at ok
  split at ok
  · split <;> omega
  · have := w.found n t ok.2
    split <;> omega

theorem withinBlock (w : Times h) {n : Nat} {x y : Option (Nat × Nat)}
    (a : legal h ⟨n,x⟩) (b : legal h ⟨n,y⟩) :
    (smaller x y ↔ offset w n x < offset w n y) ∧
    (offset w n x = offset w n y → x = y) := by
  rcases x with _|⟨i,t⟩ <;> rcases y with _|⟨j,u⟩
  · simp [smaller]
  · have := point w b
    simp [offset,smaller]; omega
  · have := point w a
    simp [offset,smaller]; omega
  · have t1 := (point w a).2
    have u1 := (point w b).2
    simp [offset,smaller]
    intro e
    subst j
    exact ⟨rfl, t1.trans u1.symm⟩

theorem exactPosition (w : Times h) {x y : Code} (a : legal h x) (b : legal h y) :
    (before x y ↔ position w x < position w y) ∧
    (position w x = position w y → x = y) := by
  rcases Nat.lt_trichotomy x.block y.block with lt|eq|gt
  · have := separates w a b lt
    exact ⟨iff_of_true (Or.inl lt) this, fun e => False.elim (by omega)⟩
  · rcases x with ⟨i,c⟩
    rcases y with ⟨j,d⟩
    change i = j at eq
    subst j
    simpa [before,position] using withinBlock w a b
  · have := separates w b a gt
    unfold before
    omega

def iso (w : Times h) : Increasing h where
  image := position w
  preserves _ _ a b := (exactPosition w a b).1.mp

theorem slot (w : Times h) (n u : Nat) (le : u ≤ w.bound.value n + 1) :
    ∃ x, legal h x ∧ position w x = start w n + u := by
  by_cases hi : u ≤ w.bound.value n
  · refine ⟨cell n (w.time n) u, ?_, rfl⟩
    change u ≤ max n (w.time n) at hi
    by_cases low : u ≤ n
    · simp [legal,cell,low]
    · have hit := w.absent n (by omega)
      simp [legal,cell,low,hit]
      omega
  · have eq : u = w.bound.value n + 1 := by omega
    exact ⟨⟨n,none⟩, trivial, by rw [eq]; rfl⟩

theorem initialSegment (w : Times h) (n j : Nat) (lt : j < start w n) :
    ∃ x, legal h x ∧ position w x = j := by
  induction n with
  | zero => simp [start] at lt
  | succ n ih =>
    by_cases lower : j < start w n
    · exact ih lower
    rw [startNext] at lt
    obtain ⟨x,a,p⟩ := slot w n (j - start w n) (by omega)
    exact ⟨x,a,by omega⟩

theorem onto (w : Times h) (j : Nat) : ∃ x, legal h x ∧ position w x = j := by
  have := advance w (Nat.zero_le (j+1))
  exact initialSegment w (j+1) j (by omega)

#print axioms codeLegal
#print axioms codeDrops
#print axioms embeddingDecides
#print axioms exactPosition
#print axioms iso
#print axioms onto

end OrdinalProperties.Blocks
