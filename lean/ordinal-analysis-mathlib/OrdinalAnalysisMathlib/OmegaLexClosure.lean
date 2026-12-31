import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Find

/-! An omega-model semantic closure theorem for finite decreasing lists.
The three graph-closure clauses are explicitly arithmetical instances
of comprehension: a coordinate, eventual coordinate equality, and a
finite path of least strict drops. They do not assume the well-ordering
closure being proved. Literal second-order derivations remain separate. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.OmegaList

def NextDrop (r : Nat→Nat→Prop) (f : Nat→Nat) (i j : Nat) : Prop :=
  i<j ∧ r (f j) (f i) ∧ ∀ k, i<k → k<j → ¬r (f k) (f i)

def DropGraph (r : Nat→Nat→Prop) (f : Nat→Nat) (n y : Nat) : Prop :=
  ∃ path : List Nat, path.length=n+1 ∧ path.getD 0 0=0 ∧
    (∀ k<n, NextDrop r f (path.getD k 0) (path.getD (k+1) 0)) ∧
    f (path.getD n 0)=y

def StableCoordinate (s : Nat→List Nat) (k v : Nat) : Prop :=
  ∃ N, ∀ n≥N, k<(s n).length ∧ (s n).getD k 0=v

/-- The roster is closed under the three given arithmetic graph formulas
with its original sequence as a parameter. For an omega-model of ACA0
(with r arithmetic), these are instances of arithmetical comprehension;
no closure under arbitrary external functions is assumed. -/
structure Roster (r : Nat→Nat→Prop) where
  nums : (Nat→Nat)→Prop
  lists : (Nat→List Nat)→Prop
  coordinate : ∀ s, lists s → ∀ N k, nums (fun j => (s (N+j)).getD k 0)
  drops : ∀ f, nums f → ∀ g, (∀ n y, g n=y ↔ DropGraph r f n y) → nums g
  stable : ∀ s, lists s → ∀ g, (∀ k v, g k=v ↔ StableCoordinate s k v) → nums g

def WO {r : Nat→Nat→Prop} (M : Roster r) (D : Nat→Prop) : Prop :=
  ∀ f, M.nums f → (∀ n, D (f n)) → ¬∀ n, r (f (n+1)) (f n)

def NonIncreasing (r : Nat→Nat→Prop) (f : Nat→Nat) : Prop :=
  ∀ i j, i≤j → f j=f i ∨ r (f j) (f i)

theorem uniqueDrop {r : Nat→Nat→Prop} {f : Nat→Nat} {i j k : Nat}
    (hj : NextDrop r f i j) (hk : NextDrop r f i k) : j=k := by
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · exact False.elim (hk.2.2 j hj.1 lt hj.2.1)
  · exact eq
  · exact False.elim (hj.2.2 k hk.1 gt hk.2.1)

theorem getDMapRange (f : Nat→Nat) {n k : Nat} (h : k<n) :
    ((List.range n).map f).getD k 0=f k := by simp [h]

theorem stableFromWO {r : Nat→Nat→Prop} (M : Roster r) (D : Nat→Prop)
    (wf : WO M D) (f : Nat→Nat) (vf : M.nums f) (legal : ∀ i, D (f i))
    (decrease : NonIncreasing r f) : ∃ N, ∀ j≥N, f j=f N := by
  classical
  by_contra h
  push Not at h
  have ex (i : Nat) : ∃ j, i<j ∧ r (f j) (f i) := by
    obtain ⟨j,ji,neq⟩ := h i
    have lt : i<j := by
      rcases Nat.eq_or_lt_of_le ji with equal|less
      · subst j; exact False.elim (neq rfl)
      · exact less
    exact ⟨j,lt,(decrease i j ji).resolve_left neq⟩
  let jump (i : Nat) := Nat.find (ex i)
  have spec (i : Nat) : NextDrop r f i (jump i) := by
    have j := Nat.find_spec (ex i)
    refine ⟨j.1,j.2,?_⟩
    intro k ki kj rk
    exact (Nat.find_min (ex i) kj) ⟨ki,rk⟩
  let idx : Nat→Nat := Nat.rec 0 (fun _ i => jump i)
  let g := f ∘ idx
  have graph (n y : Nat) : g n=y ↔ DropGraph r f n y := by
    constructor
    · intro eq
      refine ⟨(List.range (n+1)).map idx,by simp,?_ ,?_ ,?_⟩
      · rw [getDMapRange idx (by omega)]; rfl
      · intro k hk
        rw [getDMapRange idx (by omega),getDMapRange idx (by omega)]
        exact spec (idx k)
      · rw [getDMapRange idx (by omega)]
        exact eq
    · rintro ⟨path,len,start,steps,eq⟩
      have pathEq : ∀ k≤n, path.getD k 0=idx k := by
        intro k kn
        induction k with
        | zero => exact start
        | succ k ih =>
          have next := steps k (by omega)
          rw [ih (by omega)] at next
          exact uniqueDrop next (spec (idx k))
      rw [pathEq n (Nat.le_refl _)] at eq
      exact eq
  exact wf g (M.drops f vf g graph) (fun n => legal (idx n)) (fun n => (spec (idx n)).2.1)

def StablePrefix (s : Nat→List Nat) (p : List Nat) (N : Nat) : Prop :=
  ∀ j≥N, ∃ rest, s j=p++rest

theorem lexCancel (r : Nat→Nat→Prop) (irr : ∀ a, ¬r a a) (p x y : List Nat) :
    List.Lex r (p++x) (p++y) ↔ List.Lex r x y := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [List.cons_lex_cons_iff,irr,ih]

theorem prefixIndex (p rest : List Nat) (k : Nat) (lt : k<p.length) :
    (p++rest).getD k 0=p.getD k 0 := by
  simp [List.getD,List.getElem?_append_left lt]

theorem nextIndex (p : List Nat) (a : Nat) (rest : List Nat) :
    (p++a::rest).getD p.length 0=a := by
  induction p with
  | nil => rfl
  | cons h p _ => simp

theorem nonemptySuffix {r : Nat→Nat→Prop} (irr : ∀ a, ¬r a a) (s : Nat→List Nat)
    (desc : ∀ i j, i<j → List.Lex r (s j) (s i)) (p : List Nat) (N j : Nat)
    (stable : StablePrefix s p N) (jn : N≤j) : ∃ a rest, s j=p++a::rest := by
  obtain ⟨rj,eq⟩ := stable j jn
  cases rj with
  | nil =>
    obtain ⟨tail,next⟩ := stable (j+1) (by omega)
    have bad := desc j (j+1) (by omega)
    rw [eq,next,lexCancel r irr] at bad
    exact False.elim (List.not_lex_nil bad)
  | cons a rest => exact ⟨a,rest,eq⟩

/-- All stabilized prefixes really extend by one coordinate, without
assuming ambient well-foundedness of r. -/
theorem stablePrefixes {r : Nat→Nat→Prop} (M : Roster r) (D : Nat→Prop)
    (irr : ∀ a, ¬r a a) (wf : WO M D) (s : Nat→List Nat) (vs : M.lists s)
    (desc : ∀ i j, i<j → List.Lex r (s j) (s i))
    (legal : ∀ n k, k<(s n).length → D ((s n).getD k 0)) :
    ∀ k, ∃ p N, p.length=k ∧ StablePrefix s p N := by
  intro k
  induction k with
  | zero => exact ⟨[],0,rfl,fun j _ => ⟨s j,rfl⟩⟩
  | succ k ih =>
    obtain ⟨p,N,len,stable⟩ := ih
    let f (j : Nat) := (s (N+j)).getD k 0
    have members := M.coordinate s vs N k
    have le : ∀ j, k<(s (N+j)).length := by
      intro j
      obtain ⟨a,tail,e⟩ := nonemptySuffix irr s desc p N (N+j) stable (by omega)
      rw [e,List.length_append,List.length_cons,len]
      omega
    have ni : NonIncreasing r f := by
      intro i j ij
      rcases Nat.eq_or_lt_of_le ij with rfl|lt
      · exact Or.inl rfl
      obtain ⟨a,tail,eqi⟩ := nonemptySuffix irr s desc p N (N+i) stable (by omega)
      obtain ⟨b,rest,eqj⟩ := nonemptySuffix irr s desc p N (N+j) stable (by omega)
      have h := desc (N+i) (N+j) (by omega)
      rw [eqi,eqj,lexCancel r irr] at h
      have e₁ : f i=a := by dsimp [f]; rw [eqi,←len]; exact nextIndex p a tail
      have e₂ : f j=b := by dsimp [f]; rw [eqj,←len]; exact nextIndex p b rest
      rw [e₁,e₂]
      exact ((List.cons_lex_cons_iff.mp h).imp_right And.left).symm
    obtain ⟨J,stab⟩ := stableFromWO M D wf f members (fun j => legal _ _ (le j)) ni
    refine ⟨p++[f J],N+J,by simp [len],?_⟩
    intro j hj
    obtain ⟨a,tail,eq⟩ := nonemptySuffix irr s desc p N j stable (by omega)
    have q : f (j-N)=a := by dsimp [f]; rw [show N+(j-N)=j by omega,eq,←len]; exact nextIndex p a tail
    have equal : a=f J := q.symm.trans (stab (j-N) (by omega))
    exact ⟨tail,by rw [eq,equal,List.append_assoc]; rfl⟩

theorem stableCoordinateUnique (s : Nat→List Nat) (k a b : Nat)
    (ha : StableCoordinate s k a) (hb : StableCoordinate s k b) : a=b := by
  obtain ⟨N,hN⟩ := ha
  obtain ⟨M,hM⟩ := hb
  exact (hN (max N M) (le_max_left _ _)).2.symm.trans (hM (max N M) (le_max_right _ _)).2

theorem stableCoordinateExists {r : Nat→Nat→Prop} (M : Roster r) (D : Nat→Prop)
    (irr : ∀ a, ¬r a a) (wf : WO M D) (s : Nat→List Nat) (vs : M.lists s)
    (desc : ∀ i j, i<j → List.Lex r (s j) (s i))
    (legal : ∀ n k, k<(s n).length → D ((s n).getD k 0)) :
    ∀ k, ∃! v, StableCoordinate s k v := by
  intro k
  obtain ⟨p,N,len,stable⟩ := stablePrefixes M D irr wf s vs desc legal (k+1)
  have st : StableCoordinate s k (p.getD k 0) := by
    refine ⟨N,fun j hj => ?_⟩
    obtain ⟨rest,eq⟩ := stable j hj
    rw [eq]
    refine ⟨by rw [List.length_append,len]; omega,prefixIndex p rest k (by omega)⟩
  exact ⟨_,st,fun b hb => stableCoordinateUnique s k b _ hb st⟩

/-- A pointwise larger list with at least the original length cannot
be lexicographically smaller. -/
theorem noLexFromPointwise (r : Nat→Nat→Prop) (asymm : ∀ a b, r a b → ¬r b a)
    (p q : List Nat) (len : p.length≤q.length)
    (larger : ∀ k<p.length, q.getD k 0=p.getD k 0 ∨ r (p.getD k 0) (q.getD k 0)) :
    ¬List.Lex r q p := by
  induction p generalizing q with
  | nil => exact List.not_lex_nil
  | cons a p ih =>
    cases q with
    | nil => simp at len
    | cons b q =>
      intro lt
      rcases List.cons_lex_cons_iff.mp lt with rab|⟨eq,tail⟩
      · rcases larger 0 (by simp) with same|more
        · change b=a at same
          subst b
          exact (asymm a a rab) rab
        · exact (asymm a b more) rab
      · exact ih q (by simpa using len) (fun k h => larger (k+1) (by simp; omega)) tail

/-- Model-semantic preservation of WO by the finite decreasing-list
lexicographic construction, using only the roster's three arithmetic
closure instances. -/
theorem lexWO {r : Nat→Nat→Prop} (M : Roster r) (D : Nat→Prop)
    (asymm : ∀ a b, r a b → ¬r b a) (wf : WO M D) (s : Nat→List Nat) (vs : M.lists s)
    (desc : ∀ i j, i<j → List.Lex r (s j) (s i))
    (legal : ∀ n k, k<(s n).length → D ((s n).getD k 0))
    (decreasing : ∀ n i j, i≤j → j<(s n).length →
      (s n).getD j 0=(s n).getD i 0 ∨ r ((s n).getD j 0) ((s n).getD i 0)) : False := by
  classical
  have irr (a : Nat) : ¬r a a := fun h => (asymm a a h) h
  have ex := stableCoordinateExists M D irr wf s vs desc legal
  let f (k : Nat) := Classical.choose (ex k).exists
  have st (k : Nat) : StableCoordinate s k (f k) := Classical.choose_spec (ex k).exists
  have graph (k v : Nat) : f k=v ↔ StableCoordinate s k v :=
    ⟨fun h => h ▸ st k,fun h => stableCoordinateUnique s k _ v (st k) h⟩
  have mem := M.stable s vs f graph
  have leg (k : Nat) : D (f k) := by
    obtain ⟨N,hn⟩ := st k
    obtain ⟨lt,eq⟩ := hn N (Nat.le_refl _)
    exact eq ▸ legal N k lt
  have ni : NonIncreasing r f := by
    intro i j ij
    obtain ⟨N,hi⟩ := st i
    obtain ⟨J,hj⟩ := st j
    obtain ⟨li,ei⟩ := hi (max N J) (le_max_left _ _)
    obtain ⟨lj,ej⟩ := hj (max N J) (le_max_right _ _)
    have h := decreasing (max N J) i j ij lj
    rwa [ei,ej] at h
  obtain ⟨K,constant⟩ := stableFromWO M D wf f mem leg ni
  have simultaneous (k : Nat) : ∃ N, ∀ n≥N, ∀ j<k, j<(s n).length ∧ (s n).getD j 0=f j := by
    induction k with
    | zero => exact ⟨0,fun n _ j h => False.elim (Nat.not_lt_zero j h)⟩
    | succ k ih =>
      obtain ⟨N,hn⟩ := ih
      obtain ⟨J,hj⟩ := st k
      refine ⟨max N J,fun n le j lt => ?_⟩
      rcases Nat.lt_or_eq_of_le (show j≤k by omega) with h|rfl
      · exact hn n ((le_max_left _ _).trans le) j h
      · exact hj n ((le_max_right _ _).trans le)
  obtain ⟨N,hn⟩ := simultaneous (K+1)
  have lk := (hn N (Nat.le_refl _) K (by omega)).1
  have ek := (hn N (Nat.le_refl _) K (by omega)).2
  obtain ⟨J,hj⟩ := simultaneous ((s N).length+1)
  let L := max J (N+1)
  have late : N<L := (Nat.lt_succ_self N).trans_le (le_max_right _ _)
  have longs : (s N).length≤(s L).length := by
    have := (hj L (le_max_left _ _) (s N).length (by omega)).1
    omega
  have larger : ∀ j<(s N).length, (s L).getD j 0=(s N).getD j 0 ∨ r ((s N).getD j 0) ((s L).getD j 0) := by
    intro j lj
    have eL := (hj L (le_max_left _ _) j (by omega)).2
    by_cases h : j≤K
    · exact Or.inl (eL.trans ((hn N (Nat.le_refl _) j (by omega)).2).symm)
    · have hdec := decreasing N K j (by omega) lj
      rw [ek] at hdec
      rw [eL,constant j (by omega)]
      exact hdec.imp_left Eq.symm
  exact noLexFromPointwise r asymm (s N) (s L) longs larger (desc N L late)

#print axioms stableFromWO
#print axioms stablePrefixes
#print axioms lexWO
end OrdinalProperties.OmegaList
