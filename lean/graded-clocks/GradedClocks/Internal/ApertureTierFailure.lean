import GradedClocks.Internal.AperturePrefix

/-! Recover accessibility directly from a complete first-failure tree.
No ordering, transitivity or pre-existing well-foundedness is assumed.
For a successful transition x → y the residual tree after that reply
is the original subtree for y, independently of the previous history. -/
namespace Aperture.Failure
open Descent (Stream reads)

abbrev Test := Nat → Nat → Nat
def put (x : Nat) (r : Stream) : Stream
  | 0 => x
  | i+1 => r i

def Bad (e : Test) (r : Stream) (n : Nat) :=
  (∀ i, i < n → e (r (i+1)) (r i) = 1) ∧ e (r (n+1)) (r n) ≠ 1

def Exact (e : Test) (t : Tree Nat) :=
  ∀ r, ∃ n, Bad e r n ∧ reads t r = n+2

def At (e : Test) (x : Nat) (t : Tree Nat) :=
  ∀ r, ∃ n, Bad e (put x r) n ∧ reads t r = n+1

variable {e : Test} {x y : Nat} {t : Tree Nat} {f : Nat → Tree Nat}

theorem Bad.unique {r i j} (a : Bad e r i) (b : Bad e r j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact False.elim (a.2 (b.1 i lt))
  · exact eq
  · exact False.elim (b.2 (a.1 j gt))

theorem At.unique {u : Tree Nat} (h : At e x t) (k : At e x u) : t = u := by
  apply Descent.determined
  intro r
  obtain ⟨i,a,g⟩ := h r
  obtain ⟨j,b,p⟩ := k r
  exact g.trans ((congrArg Nat.succ (a.unique b)).trans p.symm)

theorem Exact.next (h : Exact e (.node f)) (x : Nat) : At e x (f x) := by
  intro r
  obtain ⟨n,a,b⟩ := h (put x r)
  exact ⟨n,a,Nat.succ.inj b⟩

theorem At.next (h : At e x (.node f)) (v : e y x = 1) : At e y (f y) := by
  intro r
  obtain ⟨n,a,b⟩ := h (put y r)
  cases n with
  | zero => exact False.elim (a.2 v)
  | succ n =>
    exact ⟨n,⟨fun i hi => a.1 (i+1) (Nat.succ_lt_succ hi),a.2⟩,Nat.succ.inj b⟩

theorem At.stop (h : At e x (.node f)) (v : e y x ≠ 1) : f y = .leaf := by
  apply Descent.determined
  intro r
  obtain ⟨n,a,b⟩ := h (put y r)
  cases n with
  | zero => exact Nat.succ.inj b
  | succ n => exact False.elim (v (a.1 0 (Nat.succ_pos n)))

theorem At.acc (h : At e x t) : Acc (fun y x => e y x = 1) x := by
  induction t generalizing x with
  | leaf =>
    obtain ⟨_,_,eq⟩ := h (fun _ => 0)
    exact False.elim (Nat.noConfusion eq)
  | node f ih => exact .intro _ fun y v => ih y (h.next v)

theorem Exact.wellFounded (h : Exact e t) : WellFounded (fun y x => e y x = 1) := by
  cases t with
  | leaf =>
    obtain ⟨_,_,eq⟩ := h (fun _ => 0)
    exact False.elim (Nat.noConfusion eq)
  | node f => exact .intro fun x => (h.next x).acc

theorem Exact.restart (h : Exact e t) :
    ∃ f : Nat → Tree Nat, t = .node f ∧
      ∀ x, f x = .node (fun y => if e y x = 1 then f y else .leaf) := by
  cases t with
  | leaf =>
    obtain ⟨_,_,eq⟩ := h (fun _ => 0)
    exact False.elim (Nat.noConfusion eq)
  | node f =>
    refine ⟨f,rfl,?_⟩
    intro x
    have a := h.next x
    cases ht : f x with
    | leaf =>
      rw [ht] at a
      obtain ⟨_,_,eq⟩ := a (fun _ => 0)
      exact False.elim (Nat.noConfusion eq)
    | node k =>
      rw [ht] at a
      congr 1
      funext y
      split
      · rename_i v; exact (a.next v).unique (h.next y)
      · rename_i v; exact a.stop v

end Aperture.Failure
