namespace LaverTools.FiniteLD.Doubling

abbrev NTable := Nat → Nat → Nat

def install (a : Nat) (old : NTable) : NTable :=
  fun c b => if c=a then extension a old b else old c b

theorem install_self (a b : Nat) (old : NTable) :
    install a old a b=extension a old b := by simp [install]

theorem install_other {a c : Nat} (neq : c≠a) (b : Nat) (old : NTable) :
    install a old c b=old c b := by simp [install,neq]

/-- A total tape-free row builder. At fuel f<2N−1 it has installed exactly
the f rows just below top. All other reads initially use the total identity
fallback but actual row construction proves those reads never occur. -/
def descend (N : Nat) : Nat → NTable
  | 0 => fun _ b => b
  | f+1 => if f<2*N-1 then install (2*N-1-(f+1)) (descend N f) else descend N f

theorem commits_old {N f c : Nat} (h : 2*N-1-(f+1)<c) (b : Nat) :
    descend N (f+1) c b=descend N f c b := by
  rw [descend]
  split
  · exact install_other (Nat.ne_of_gt h) _ _
  · rfl

theorem commits_new {N f : Nat} (live : f<2*N-1) (b : Nat) :
    descend N (f+1) (2*N-1-(f+1)) b=
      extension (2*N-1-(f+1)) (descend N f) b := by
  rw [descend, if_pos live]
  exact install_self _ _ _

theorem later_keeps_committed {N f c : Nat}
    (h : 2*N-1-f≤c) (steps b : Nat) :
    descend N (f+steps) c b=descend N f c b := by
  induction steps with
  | zero => rfl
  | succ d ih =>
    change descend N ((f+d)+1) c b=descend N f c b
    by_cases live : f+d<2*N-1
    · have hc : 2*N-1-(f+d+1)<c := by omega
      exact (commits_old hc b).trans ih
    · rw [descend, if_neg live]
      exact ih

theorem saturated {N f : Nat} (h : 2*N-1≤f) (d c b : Nat) :
    descend N (f+d) c b=descend N f c b :=
  later_keeps_committed (by omega) d b

#print axioms later_keeps_committed
end LaverTools.FiniteLD.Doubling

