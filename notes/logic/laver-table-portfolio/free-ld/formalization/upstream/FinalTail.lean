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

theorem doubling {n : Nat} {op : Rank n → Rank n → Rank n} (L : Laws op) :
    Laws (doubleOp (n+1)) :=
  laws_of_recurrence (double_complete (Nat.zero_lt_succ _) (old_support L))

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

#print axioms doubling
#print axioms double_projection
#print axioms dyadic_iff_exists
end LaverTools.FiniteLD.Doubling

