namespace LaverTools.FiniteLD

section Walk
variable {A : Type} {f : Nat → A} (step : A → A) (run : ∀ k, f (k+1)=step (f k))
include step run

theorem walk_congr {i j : Nat} (e : f i=f j) (d : Nat) :
    f (i+d)=f (j+d) := by
  induction d with
  | zero => simpa only [Nat.add_zero] using e
  | succ d ih =>
    change f ((i+d)+1)=f ((j+d)+1)
    rw [run, run, ih]

theorem walk_period {p : Nat} (ret : f p=f 0) (k : Nat) :
    f (k+p)=f k := by
  simpa only [Nat.add_comm k p, Nat.zero_add] using walk_congr step run ret k

theorem walk_mul_period {p : Nat} (ret : f p=f 0) (k d : Nat) :
    f (k+p*d)=f k := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.mul_succ, ← Nat.add_assoc, walk_period step run ret, ih]

theorem walk_mod {p : Nat} (ret : f p=f 0) (k : Nat) :
    f (k%p)=f k := by
  have eq := walk_mul_period step run ret (k%p) (k/p)
  rw [Nat.mod_add_div] at eq
  exact eq.symm

theorem walk_firstCycle_inj {p i j : Nat} (ret : f p=f 0)
    (firstReturn : ∀ r, 0<r → r<p → f r ≠ f 0)
    (hi : i<p) (hj : j<p) (e : f i=f j) : i=j := by
  suffices noLess : ∀ a b : Nat, a<b → b<p → f a=f b → False by
    obtain h|h|h := Nat.lt_trichotomy i j
    · exact False.elim (noLess i j h hj e)
    · exact h
    · exact False.elim (noLess j i h hi e.symm)
  intro a b hab hb habf
  have eq := walk_congr step run habf (p-b)
  have ep : b+(p-b)=p := by omega
  rw [ep, ret] at eq
  exact firstReturn (a+(p-b)) (by omega) (by omega) eq

end Walk

/-- Construct the finite roster from a first positive row return.
The determining step is the actual LD recurrence at columns modulo N. -/
def rosterOfFirstReturn {n p : Nat} {op : Rank n → Rank n → Rank n}
    (law : Laws op) (a : Rank n) (hp : 0<p)
    (ret : op a (natColumn n p)=op a (first n))
    (early : ∀ r, 0<r → r<p → op a (natColumn n r) ≠ op a (first n)) :
    ImageRoster op a (p-1) where
  emb i := op a (natColumn n i.val)
  inj := by
    intro i j e
    let f (k : Nat) := op a (natColumn n k)
    have run : ∀ k, f (k+1) = op (f k) (cycle a) := by
      intro k
      dsimp [f]
      rw [natColumn_succ, recurrence law]
    have r : f p=f 0 := by simpa [f, natColumn_zero] using ret
    have h : ∀ k, 0<k → k<p → f k≠f 0 := by
      simpa [f, natColumn_zero] using early
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (walk_firstCycle_inj (fun c => op c (cycle a)) run r h
        (by omega) (by omega) e)
  orbit k := by
    let f (k : Nat) := op a (natColumn n k)
    have run : ∀ k, f (k+1) = op (f k) (cycle a) := by
      intro k
      dsimp [f]
      rw [natColumn_succ, recurrence law]
    have r : f p=f 0 := by simpa [f, natColumn_zero] using ret
    change f (k%(p-1+1))=f k
    rw [show p-1+1=p by omega]
    exact walk_mod (fun c => op c (cycle a)) run r k

#print axioms walk_firstCycle_inj
#print axioms rosterOfFirstReturn
end LaverTools.FiniteLD

