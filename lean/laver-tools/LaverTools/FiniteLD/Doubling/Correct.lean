import LaverTools.FiniteLD.Necessary
import LaverTools.FiniteLD.Doubling.Build

/-! Canonical old support, Fin-valued doubling, and correctness. -/

namespace LaverTools.FiniteLD

structure CompleteRecurrence {n : Nat} (op : Rank n → Rank n → Rank n) : Prop where
  gen : ∀ a, op a (first n)=cycle a
  leftTop : ∀ b, op (top n) b=b
  rightTop : ∀ a, op a (top n)=top n
  next : ∀ a b, op a (cycle b)=op (op a b) (cycle a)
  grows : ∀ a b, a.val<n → a.val<(op a b).val

theorem laws_of_recurrence {n} {op : Rank n → Rank n → Rank n}
    (R : CompleteRecurrence op) : Laws op := by
  refine ⟨R.gen, ?_⟩
  suffices H : ∀ d, ∀ a b : Rank n, (n-a.val)*(n+1)+(n-b.val)=d →
      ∀ k (hk : k<n+1), op a (op b ⟨k,hk⟩)=op (op a b) (op a ⟨k,hk⟩) by
    intro a b c
    exact H _ a b rfl c.val c.isLt
  intro d
  induction d using Nat.strongRecOn with
  | ind d prev =>
    intro a b hd k hk
    have av := a.isLt
    have bv := b.isLt
    by_cases ha : a.val<n
    · by_cases hb : b.val<n
      · induction k with
        | zero =>
          change op a (op b (first n))=op (op a b) (op a (first n))
          rw [R.gen, R.gen, R.next]
        | succ k ih =>
          let c : Rank n := ⟨k,by omega⟩
          have hc : c.val<n := by dsimp [c]; omega
          have cb := R.grows b c hb
          have ab := R.grows a b ha
          have ac := R.grows a c ha
          have x := (op b c).isLt
          have y := (op a b).isLt
          have z := (op a c).isLt
          have e : cycle c=⟨k+1,hk⟩ := by simp [cycle, hc, c]
          rw [← e]
          calc
            op a (op b (cycle c)) =
                op a (op (op b c) (cycle b)) := by rw [R.next b c]
            _ = op (op a (op b c)) (op a (cycle b)) :=
              prev ((n-a.val)*(n+1)+(n-(op b c).val)) (by omega) a (op b c) rfl
                (cycle b).val (cycle b).isLt
            _ = op (op (op a b) (op a c)) (op (op a b) (cycle a)) := by
              rw [ih c.isLt, R.next a b]
            _ = op (op a b) (op (op a c) (cycle a)) :=
              (prev ((n-(op a b).val)*(n+1)+(n-(op a c).val)) (by
                have e : n-(op a b).val+1 ≤ n-a.val := by omega
                have le := Nat.mul_le_mul_right (n+1) e
                rw [Nat.add_mul, Nat.one_mul] at le
                omega)
                (op a b) (op a c) rfl (cycle a).val (cycle a).isLt).symm
            _ = op (op a b) (op a (cycle c)) := by rw [R.next a c]
      · have eq : b=top n := Fin.ext (by simp [top]; omega)
        rw [eq, R.leftTop, R.rightTop, R.leftTop]
    · have eq : a=top n := Fin.ext (by simp [top]; omega)
      rw [eq, R.leftTop, R.leftTop, R.leftTop]

end LaverTools.FiniteLD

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

end Doubling
end LaverTools.FiniteLD
namespace LaverTools.FiniteLD.Doubling

/-- Fin-valued readout of the total descending Nat table. -/
def doubleOp (N : Nat) (a b : Rank (2*N-1)) : Rank (2*N-1) :=
  natColumn (2*N-1) (descend N (2*N-1) a.val b.val)

theorem double_complete {N : Nat} {low : NTable}
    (hN : 0<N) (S : OldSupport N low) : CompleteRecurrence (doubleOp N) := by
  let T := descend N (2*N-1)
  have P : Partial N 0 low T := full_partial hN S
  have width : 2*N-1+1=2*N := by omega
  have val (a b : Rank (2*N-1)) : (doubleOp N a b).val=T a.val b.val := by
    change (T a.val b.val)%(2*N-1+1)=T a.val b.val
    apply Nat.mod_eq_of_lt
    exact Nat.lt_of_lt_of_eq (P.bound _ _ (Nat.zero_le _) (by have h := a.isLt; omega)
      (by have h := b.isLt; omega)) width.symm
  have cyc (b : Rank (2*N-1)) : (cycle b).val=(b.val+1)%(2*N) := by
    have eq := congrArg Fin.val (natColumn_succ (2*N-1) b.val)
    rw [natColumn_val] at eq
    change (b.val+1)%(2*N-1+1)=(cycle b).val at eq
    exact eq.symm.trans (congrArg (fun W => (b.val+1)%W) width)
  constructor
  · intro a
    apply Fin.ext
    rw [val]
    change T a.val 0 = (cycle a).val
    have av := a.isLt
    by_cases h : a.val<2*N-1
    · rw [P.first _ (Nat.zero_le _) h]
      simp [cycle,h]
    · have e : a.val=2*N-1 := by omega
      rw [e,P.top _ (by omega)]
      simp [cycle,h,first]
  · intro b
    apply Fin.ext
    rw [val]
    exact P.top _ (by have h := b.isLt; omega)
  · intro a
    apply Fin.ext
    rw [val]
    change T a.val (2*N-1)=2*N-1
    by_cases h : a.val<2*N-1
    · exact P.last _ (Nat.zero_le _) h
    · have av := a.isLt
      have e : a.val=2*N-1 := by omega
      rw [e, P.top _ (by omega)]
  · intro a b
    apply Fin.ext
    rw [val, val, val]
    by_cases aa : a.val<2*N-1
    · rw [cyc b, show (cycle a).val=a.val+1 by simp [cycle,aa]]
      exact P.cyclic _ _ (Nat.zero_le _) aa (by have h := b.isLt; omega)
    · have av := a.isLt
      have ea : a.val=2*N-1 := by omega
      have zb : (cycle a).val=0 := by simp [cycle,aa,first]
      rw [ea, P.top _ (by have h := (cycle b).isLt; omega),
        P.top _ (by have h := b.isLt; omega), zb]
      have bv := b.isLt
      by_cases bb : b.val<2*N-1
      · rw [P.first _ (Nat.zero_le _) bb]
        simp [cycle,bb]
      · have e : b.val=2*N-1 := by omega
        rw [e,P.top _ (by omega)]
        simp [cycle,bb,first]
  · intro a b h
    rw [val]
    exact P.grow _ _ (Nat.zero_le _) h (by have hh := b.isLt; omega)

/-- The concrete descending-row constructor doubles a table with the defining laws. -/
theorem doubling {n : Nat} {op : Rank n → Rank n → Rank n} (L : Laws op) :
    Laws (doubleOp (n+1)) :=
  laws_of_recurrence (double_complete (Nat.zero_lt_succ _) (old_support L))

/-- Reducing both input ranks and the output rank preserves the doubled operation. -/
theorem double_projection {n : Nat} {op : Rank n → Rank n → Rank n} (L : Laws op)
    (a b : Rank (2*(n+1)-1)) :
    (doubleOp (n+1) a b).val%(n+1)=oldLow op a.val b.val := by
  let T := descend (n+1) (2*(n+1)-1)
  have P : Partial (n+1) 0 (oldLow op) T := full_partial (Nat.zero_lt_succ _) (old_support L)
  have av := a.isLt
  have bv := b.isLt
  have v : (doubleOp (n+1) a b).val=T a.val b.val := by
    apply Nat.mod_eq_of_lt
    exact Nat.lt_of_lt_of_eq (P.bound a.val b.val (Nat.zero_le _) (by omega) (by omega)) (by omega)
  rw [v, P.proj _ _ (Nat.zero_le _) (by omega) (by omega)]
  unfold oldLow
  have e (x : Nat) : natColumn n (x%(n+1))=natColumn n x :=
    Fin.ext (Nat.mod_mod _ _)
  rw [e,e]

theorem dyadic_exists : ∀ e, ∃ n, n+1=2^e ∧ ∃ op : Rank n → Rank n → Rank n, Laws op := by
  intro e
  induction e with
  | zero =>
    refine ⟨0,rfl,(fun a _ => a),?_⟩
    constructor
    · intro a
      apply Fin.ext
      have h := a.isLt
      have a0 : a.val=0 := by omega
      simp [cycle, first]
    · intros
      rfl
  | succ e ih =>
    obtain ⟨n,hn,op,L⟩ := ih
    refine ⟨2*(n+1)-1,?_,doubleOp (n+1),doubling L⟩
    rw [show 2*(n+1)-1+1=2*(n+1) by omega,hn,Nat.pow_succ,Nat.mul_comm]

/-- The defining laws are realizable exactly at positive dyadic cardinalities. -/
theorem dyadic_iff_exists (n : Nat) :
    (∃ op : Rank n → Rank n → Rank n, Laws op) ↔ ∃ e, n+1=2^e := by
  constructor
  · intro h
    obtain ⟨op,L⟩ := h
    exact dyadic_necessary n op L
  · intro h
    obtain ⟨e,E⟩ := h
    obtain ⟨m,M,op,L⟩ := dyadic_exists e
    have nm : n=m := by omega
    subst m
    exact ⟨op,L⟩

end LaverTools.FiniteLD.Doubling

