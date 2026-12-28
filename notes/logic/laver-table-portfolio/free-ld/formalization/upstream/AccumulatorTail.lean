namespace LaverTools.FiniteLD.Doubling

structure OldSupport (N : Nat) (low : NTable) : Prop where
  top : ∀ b<N, low (N-1) b=b
  projection : ∀ a<2*N-1, ∀ b<2*N,
    walk ((a+1)%N) (fun x => low x ((a+1)%N)) b=low (a%N) (b%N)
  phase : ∀ a<2*N-1, ∃ p, 0<p ∧ p ∣ N ∧
    ∀ k, walk ((a+1)%N) (fun x => low x ((a+1)%N)) k=N-1 ↔ k%p=p-1

theorem initial_partial {N : Nat} {low : NTable} (hp : 0<N) (s : OldSupport N low) :
    Partial N (2*N-1) low (descend N 0) := by
  constructor
  · intro c b hc cb bb
    exact bb
  · intro c b hc cb bb
    omega
  · intro b hb
    rfl
  · intro c b hc cb bb
    have z : c=2*N-1 := by omega
    change b % N = low (c%N) (b%N)
    rw [z, pred_mod_of_dvd (by omega : 0<2*N) (Nat.dvd_mul_left N 2)]
    exact (s.top _ (Nat.mod_lt _ hp)).symm
  · intro c hc cb
    omega
  · intro c hc cb
    omega
  · intro c b hc cb bb
    omega

theorem prefix_partial {N : Nat} {low : NTable} (hp : 0<N) (s : OldSupport N low)
    (f : Nat) (hf : f≤2*N-1) : Partial N (2*N-1-f) low (descend N f) := by
  induction f with
  | zero => exact initial_partial hp s
  | succ f ih =>
    let a := 2*N-1-(f+1)
    have live : f<2*N-1 := by omega
    have ha : a<2*N-1 := by dsimp [a]; omega
    have P := ih (by omega)
    have ea : 2*N-1-f=a+1 := by dsimp [a]; omega
    rw [ea] at P
    obtain ⟨p,pos,div,phase⟩ := s.phase a ha
    obtain ⟨T,_⟩ := extension_phase hp pos div ha P.upper phase
    have J := P.addRow hp ha (s.projection a ha) T
    change Partial N a low (descend N (f+1))
    rw [descend, if_pos live]
    exact J

theorem full_partial {N : Nat} {low : NTable} (hp : 0<N) (s : OldSupport N low) :
    Partial N 0 low (descend N (2*N-1)) := by
  simpa only [Nat.sub_self] using prefix_partial hp s (2*N-1) (Nat.le_refl _)

#print axioms full_partial
end LaverTools.FiniteLD.Doubling

