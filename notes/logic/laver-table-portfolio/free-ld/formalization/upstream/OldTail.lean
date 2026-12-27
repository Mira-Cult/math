namespace LaverTools.FiniteLD

theorem ImageRoster.phase_top {n m : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (S : ImageRoster op a m) (law : Laws op) (ha : a.val<n) :
    ∀ k, (op a (natColumn n k)).val=n ↔ k%(m+1)=m := by
  let f (k : Nat) := op a (natColumn n k)
  have step (k : Nat) : f (k+1)=op (f k) (cycle a) := by
    dsimp [f]
    rw [natColumn_succ, recurrence law]
  have ret : f (m+1)=f 0 := by
    have x := S.orbit (m+1)
    have z := S.orbit 0
    rw [natColumn_wrap] at x
    rw [natColumn_zero] at z
    exact x.symm.trans z
  have base : f 0=cycle a := by dsimp [f]; rw [natColumn_zero,law.gen]
  have fs : (f 0).val=a.val+1 := by rw [base]; simp [cycle,ha]
  have terminal : (f m).val=n := by
    have bound := (f m).isLt
    by_cases under : (f m).val<n
    · have recent := growth law a (natColumn n m) ha
      change a.val<(f m).val at recent
      have next := growth law (f m) (cycle a) under
      rw [← step, ret, fs] at next
      omega
    · omega
  have early : ∀ j<m, (f j).val≠n := by
    intro j hj zero
    have topEq : f j=top n := Fin.ext zero
    have ee := step j
    rw [topEq, top_row law (cycle a).val (cycle a).isLt, ← base] at ee
    have jj : natColumn m (j+1)=natColumn m 0 :=
      S.inj ((S.orbit _).trans (ee.trans (S.orbit _).symm))
    have e := congrArg (fun x : Rank m => x.val) jj
    change (j+1)%(m+1)=0%(m+1) at e
    rw [Nat.mod_eq_of_lt (by omega : j+1<m+1),Nat.zero_mod] at e
    omega
  intro k
  have rep : f (k%(m+1))=f k := by
    have ee : natColumn m (k%(m+1))=natColumn m k := Fin.ext (Nat.mod_mod _ _)
    exact (S.orbit _).symm.trans ((congrArg S.emb ee).trans (S.orbit _))
  change (f k).val=n ↔ k%(m+1)=m
  rw [← rep]
  refine ⟨?_,?_⟩
  ·
    intro e
    have lt : k%(m+1)<m+1 := Nat.mod_lt k (Nat.zero_lt_succ m)
    by_cases klt : k%(m+1)<m
    · exact False.elim (early _ klt e)
    · omega
  · intro h
    rw [h]
    exact terminal

namespace Doubling

def oldLow {n : Nat} (op : Rank n → Rank n → Rank n) (a b : Nat) : Nat :=
  (op (natColumn n a) (natColumn n b)).val

theorem old_walk {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) (a : Nat) : ∀ b,
      walk ((a+1)%(n+1)) (fun x => oldLow op x ((a+1)%(n+1))) b =
        oldLow op a b := by
  intro b
  have aux : natColumn n ((a+1)%(n+1))=cycle (natColumn n a) := by
    rw [← natColumn_succ]
    exact Fin.ext (Nat.mod_mod _ _)
  induction b with
  | zero =>
    change (a+1)%(n+1) = (op (natColumn n a) (natColumn n 0)).val
    rw [natColumn_zero, L.gen, ← natColumn_succ]
    rfl
  | succ b ih =>
    change oldLow op (walk ((a+1)%(n+1))
      (fun x => oldLow op x ((a+1)%(n+1))) b) ((a+1)%(n+1))=oldLow op a (b+1)
    rw [ih]
    unfold oldLow
    rw [natColumn_val, aux, natColumn_succ, recurrence L (natColumn n a) (natColumn n b)]

theorem old_support {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) : OldSupport (n+1) (oldLow op) := by
  have topCol : natColumn n n=top n := Fin.ext (Nat.mod_eq_of_lt (by omega))
  constructor
  · intro b hb
    change (op (natColumn n n) (natColumn n b)).val=b
    rw [topCol, top_row L]
    exact Nat.mod_eq_of_lt hb
  · intro a ha b hb
    rw [old_walk L]
    unfold oldLow
    have e (x : Nat) : natColumn n (x%(n+1))=natColumn n x :=
      Fin.ext (Nat.mod_mod _ _)
    rw [e,e]
  · intro a ha
    let A := natColumn n a
    have aa := A.isLt
    by_cases h : A.val<n
    · obtain ⟨m,_,⟨S⟩⟩ := actual_image L A h
      refine ⟨m+1,by omega,S.width_dvd,?_⟩
      intro k
      rw [old_walk L]
      exact S.phase_top L h k
    · have eq : A=top n := Fin.ext (by simp [top]; omega)
      refine ⟨n+1,by omega,Nat.dvd_refl _,?_⟩
      intro k
      rw [old_walk L]
      change (op A (natColumn n k)).val=n+1-1 ↔ k%(n+1)=n+1-1
      rw [eq,top_row L]
      rfl

#print axioms ImageRoster.phase_top
#print axioms old_support
end Doubling
end LaverTools.FiniteLD
