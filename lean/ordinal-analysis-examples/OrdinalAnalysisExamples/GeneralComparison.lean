import OrdinalAnalysisExamples.Comparison
import OrdinalAnalysisExamples.Readers

/-! Exact finite first-reply bound versus comparison for arbitrary source
trees of numerical histories. Article 1, Proposition 3.2. The rank-omega
assumption is used only to ensure these first bounds exist externally;
the conversions themselves require exactly the supplied map. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.General
abbrev Tree := Reader.Tree
abbrev History := Reader.History

structure FirstBound (S : Tree) where
  value : Nat → Nat
  covers : ∀ (u : History) n, S.legal (u ++ [n]) → u.length ≤ value n

structure OmegaLabel (S : Tree) where
  value : History → Nat
  /-- The root stands for ω, so its numerical field is a dummy.
  Every proper nonroot step lowers an ordinary natural number. -/
  drops : ∀ {a : Nat} {p : History}, S.legal (a::p) → p ≠ [] →
    value (a::p) < value p

structure IntoQ (S : Tree) where
  send : History → Node
  root : send [] = .root
  step : ∀ {a : Nat} {p : History}, S.legal (a::p) → Edge empty (send p) (send (a::p))

variable {S : Tree}

def first : History → Nat
  | [] => 0
  | a :: p => if p = [] then a else first p

theorem firstAppend (u : History) (n : Nat) : first (u ++ [n]) = n := by
  induction u with
  | nil => simp [first]
  | cons a u ih => simp [first,ih]

theorem existsAppend (u : History) (ne : u ≠ []) : ∃ v n, u = v ++ [n] := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    by_cases h : u = []
    · exact ⟨[],a,by simp [h]⟩
    · obtain ⟨v,n,rfl⟩ := ih h
      exact ⟨a::v,n,rfl⟩

def depth (u : History) := u.length - 1

theorem depthAppend (u : History) (n : Nat) : depth (u ++ [n]) = u.length := by
  simp [depth]

theorem FirstBound.coversAll (b : FirstBound S) {u : History}
    (ok : S.legal u) (ne : u ≠ []) : depth u ≤ b.value (first u) := by
  obtain ⟨v,n,rfl⟩ := existsAppend u ne
  rw [depthAppend,firstAppend]
  exact b.covers v n ok

def FirstBound.label (b : FirstBound S) : OmegaLabel S where
  value u := b.value (first u) - depth u
  drops := by
    intro a u ok ne
    obtain ⟨v,n,rfl⟩ := existsAppend u ne
    have h := b.covers (a::v) n ok
    change b.value (first ((a::v) ++ [n])) - depth ((a::v) ++ [n]) < b.value (first (v++[n])) - depth (v++[n])
    simp only [firstAppend,depthAppend,List.length_cons] at h ⊢
    omega

theorem OmegaLabel.pathLength (m : OmegaLabel S) (u : History) (n : Nat)
    (ok : S.legal (u++[n])) : u.length + m.value (u++[n]) ≤ m.value [n] := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have less := m.drops ok (by simp)
    have h := ih (S.parent ok)
    change m.value ((a::u)++[n]) < m.value (u++[n]) at less
    change u.length+1 + m.value ((a::u)++[n]) ≤ m.value [n]
    omega

def OmegaLabel.bound (m : OmegaLabel S) : FirstBound S where
  value n := m.value [n]
  covers u n ok := by have := m.pathLength u n ok; omega

def route (k : Nat) : Nat → Node
  | 0 => .first k
  | j+1 => .tail k k j

theorem routeMore {k j : Nat} (h : j ≤ k+1) : j > 0 →
    Edge empty (route k (j-1)) (route k j) := by
  intro pos
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero => exact Edge.reply k k
    | succ j =>
      apply Edge.tick
      rw [diagonal]
      omega

def FirstBound.compare (b : FirstBound S) : IntoQ S where
  send u := if u = [] then .root else route (b.value (first u)) (depth u)
  root := rfl
  step := by
    intro a u ok
    by_cases h : u = []
    · subst u
      simp [first, depth, route]
      exact Edge.ask _
    · obtain ⟨v,n,rfl⟩ := existsAppend u h
      have cap := b.covers (a::v) n ok
      have lem := routeMore (k:=b.value n) (j:=v.length+1) (by simp only [List.length_cons] at cap; omega)
        (by omega)
      have f : first (a :: (v ++ [n])) = n := firstAppend (a::v) n
      have z : depth (a :: (v ++ [n])) = v.length+1 := depthAppend (a::v) n
      simpa [firstAppend, depthAppend, f,z] using lem

def IntoQ.label (f : IntoQ S) : OmegaLabel S where
  value u := boundQ.labelling.label (f.send u)
  drops := by
    intro a u ok ne
    apply boundQ.labelling.drops (f.step ok)
    cases u with
    | nil => contradiction
    | cons b v => exact edge_ne_root (f.step (S.parent ok))

/-- All three conversions are explicit total functions on list codes
and call only the supplied map. Consequently the same construction
works relative to every oracle realizing that map. -/
theorem converts :
    (Nonempty (IntoQ S) ↔ Nonempty (FirstBound S)) ∧
    (Nonempty (FirstBound S) ↔ Nonempty (OmegaLabel S)) :=
  ⟨⟨fun ⟨f⟩ => ⟨f.label.bound⟩, fun ⟨b⟩ => ⟨b.compare⟩⟩,
   
⟨fun ⟨b⟩ => ⟨b.label⟩, fun ⟨m⟩ => ⟨m.bound⟩⟩⟩

#print axioms FirstBound.compare
#print axioms IntoQ.label
#print axioms converts
end OrdinalProperties.General
