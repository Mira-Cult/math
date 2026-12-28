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

#print axioms Partial.addRow
end LaverTools.FiniteLD.Doubling

