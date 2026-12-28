import LaverTools.FiniteLD.Doubling.Row

/-! Descending row accumulator and typed committed-row invariants. -/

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
  rw [descend, ite_eq_left live]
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
    · rw [descend, ite_eq_right live]
      exact ih

theorem saturated {N f : Nat} (h : 2*N-1≤f) (d c b : Nat) :
    descend N (f+d) c b=descend N f c b :=
  later_keeps_committed (by omega) d b

end LaverTools.FiniteLD.Doubling

namespace LaverTools.FiniteLD.Doubling

/-- Verified rows at and above cut, with genuinely scoped recurrence.
Top's own recurrence uses all first-column cases and is left to closure. -/
structure Partial (N cut : Nat) (low T : NTable) : Prop where
  bound : ∀ c b, cut≤c → c<2*N → b<2*N → T c b<2*N
  grow : ∀ c b, cut≤c → c<2*N-1 → b<2*N → c<T c b
  top : ∀ b, b<2*N → T (2*N-1) b=b
  proj : ∀ c b, cut≤c → c<2*N → b<2*N → T c b%N=low (c%N) (b%N)
  first : ∀ c, cut≤c → c<2*N-1 → T c 0=c+1
  last : ∀ c, cut≤c → c<2*N-1 → T c (2*N-1)=2*N-1
  cyclic : ∀ c b, cut≤c → c<2*N-1 → b<2*N →
    T c ((b+1)%(2*N))=T (T c b) (c+1)

theorem Partial.upper {N a : Nat} {low T : NTable} (P : Partial N (a+1) low T) :
    UpperRows N a low T :=
  ⟨P.bound,P.grow,P.top,P.proj⟩

theorem Partial.addRow {N a : Nat} {low T : NTable}
    (hN : 0<N) (ha : a<2*N-1)
    (P : Partial N (a+1) low T)
    (sourceProjection : ∀ b, b<2*N →
      walk ((a+1)%N) (fun x => low x ((a+1)%N)) b=low (a%N) (b%N))
    (S : Phase (2*N) (extension a T)) :
    Partial N a low (install a T) := by
  let U := P.upper
  have splitAt : ∀ c, a≤c → c=a ∨ a+1≤c := by
    intro c h
    omega
  have preserve : ∀ c b, a+1≤c → install a T c b=T c b := by
    intro c b h
    exact install_other (by omega) b T
  constructor
  · intro c b hc ch bh
    rcases splitAt c hc with rfl|h
    · rw [install_self]
      exact (extension_range ha U b).2
    · rw [preserve c b h]
      exact P.bound c b h ch bh
  · intro c b hc ch bh
    rcases splitAt c hc with rfl|h
    · rw [install_self]
      exact (extension_range ha U b).1
    · rw [preserve c b h]
      exact P.grow c b h ch bh
  · intro b hb
    rw [preserve _ b (by omega), P.top _ hb]
  · intro c b hc ch bh
    rcases splitAt c hc with rfl|h
    · rw [install_self, extension_projection ha U]
      exact sourceProjection b bh
    · rw [preserve c b h, P.proj c b h ch bh]
  · intro c hc ch
    rcases splitAt c hc with rfl|h
    · rw [install_self]
      rfl
    · rw [preserve c 0 h, P.first c h ch]
  · intro c hc ch
    rcases splitAt c hc with rfl|h
    · rw [install_self]
      exact phase_wrap (by omega) S
    · rw [preserve c _ h, P.last c h ch]
  · intro c b hc ch bh
    rcases splitAt c hc with rfl|h
    · rw [install_self, install_self,
          preserve _ _ (extension_range ha U b).1]
      exact extension_cyclic_recurrence ha bh U S
    · rw [preserve c _ h, preserve c b h]
      have h2 : a+1≤T c b := Nat.le_trans h (Nat.le_of_lt (P.grow c b h ch bh))
      rw [preserve _ _ h2]
      exact P.cyclic c b h ch bh

end LaverTools.FiniteLD.Doubling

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
    rw [descend, ite_eq_left live]
    exact J

theorem full_partial {N : Nat} {low : NTable} (hp : 0<N) (s : OldSupport N low) :
    Partial N 0 low (descend N (2*N-1)) := by
  simpa only [Nat.sub_self] using prefix_partial hp s (2*N-1) (Nat.le_refl _)

end LaverTools.FiniteLD.Doubling

