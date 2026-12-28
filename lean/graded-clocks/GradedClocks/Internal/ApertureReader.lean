import GradedClocks.Internal.AperturePrefix

namespace Aperture.Addressed
open Batch
inductive Query where
  | answer (v : Nat)
  | read (address : Nat) (children : Nat → Query)

def task : Query → Task
  | .answer v, _ => v
  | .read a k, f => task (k (f a)) f
end Aperture.Addressed

namespace Aperture.Cache
open Addressed Descent

-- Chronological cache. A repeated or backwards read has zero deficit.
def lookup (p : List Nat) (i : Nat) := p[i]?.getD 0

def fill (e : Nat → Nat → Nat) : Nat → List Nat → (List Nat → Tree Nat) → Tree Nat
  | 0, p, k => k p
  | n+1, p, k => .node fun y =>
    if p.length = 0 ∨ e y (lookup p (p.length-1)) = 1 then fill e n (p ++ [y]) k
    else .leaf

def reader (e : Nat → Nat → Nat) : Query → List Nat → Tree Nat
  | .answer m, p => fill e (m+2-p.length) p (fun _ => .leaf)
  | .read i k, p => fill e (i+1-p.length) p (fun q => reader e (k (lookup q i)) q)

def cache (g : Stream) (n : Nat) := (List.range n).map g
def suffixFrom (g : Stream) (n : Nat) := fun i => g (n+i)

theorem len (g n) : (cache g n).length = n := by simp [cache]
theorem fetch {g i n} (h : i < n) : lookup (cache g n) i = g i := by
  simp [cache,lookup,h]

variable (e : Nat → Nat → Nat) (g : Stream)

def Valid (n : Nat) := ∀ j, j+1 < n → e (g (j+1)) (g j) = 1

def Exact (n : Nat) (t : Tree Nat) :=
  ∃ m, (∀ j, j < m → e (g (j+1)) (g j) = 1) ∧ e (g (m+1)) (g m) ≠ 1 ∧
    n + reads t (suffixFrom g n) = m+2

theorem next {n : Nat} {k : Nat → Tree Nat} (h : Exact e g (n+1) (k (g n))) :
    Exact e g n (.node k) := by
  obtain ⟨m,earlier,fail,count⟩ := h
  refine ⟨m,earlier,fail,?_⟩
  have tailEq : tail (suffixFrom g n) = suffixFrom g (n+1) := by
    funext i; simp only [tail,suffixFrom]; congr 1; omega
  rw [reads,tailEq,show suffixFrom g n 0 = g n from rfl]
  omega

theorem fillExact (more n : Nat) (k : List Nat → Tree Nat)
    (valid : Valid e g n)
    (cont : Valid e g (n+more) → Exact e g (n+more) (k (cache g (n+more)))) :
    Exact e g n (fill e more (cache g n) k) := by
  induction more generalizing n with
  | zero => exact cont valid
  | succ m ih =>
    rw [fill]
    apply next
    rw [len]
    have step : cache g n ++ [g n] = cache g (n+1) := by simp [cache,List.range_succ]
    split
    next h =>
      rw [step]
      apply ih
      · intro j hj
        by_cases lt : j+1 < n
        · exact valid j lt
        have eq : n = j+1 := by omega
        subst n
        simpa [fetch (g := g) (Nat.lt_succ_self j)] using h
      · rw [show n+1+m = n+(m+1) by omega]
        exact cont
    next h =>
      cases n with
      | zero => simp at h
      | succ i =>
        simp [fetch (g := g) (Nat.lt_succ_self i)] at h
        exact ⟨i,fun j hj => valid j (by omega),h,rfl⟩

theorem run (q : Query) (n : Nat) (valid : Valid e g n)
    (witness : e (g (task q g+1)) (g (task q g)) ≠ 1) :
    Exact e g n (reader e q (cache g n)) := by
  induction q generalizing n with
  | answer m =>
    rw [reader,len]
    apply fillExact e g _ _ _ valid
    intro ok
    exact False.elim (witness (ok m (by omega)))
  | read i k ih =>
    rw [reader,len]
    apply fillExact e g _ _ _ valid
    intro ok
    rw [fetch (g := g) (i := i) (n := n + (i + 1 - n)) (by omega)]
    exact ih (g i) _ ok witness

theorem firstInvalid (q : Query)
    (witness : e (g (task q g+1)) (g (task q g)) ≠ 1) :
    ∃ m, (∀ j, j < m → e (g (j+1)) (g j) = 1) ∧ e (g (m+1)) (g m) ≠ 1 ∧
      reads (reader e q []) g = m+2 := by
  have h := run e g q 0 (fun _ lt => by omega) witness
  have e0 : suffixFrom g 0 = g := by funext i; simp [suffixFrom]
  simpa [Exact,cache,e0] using h

#print axioms firstInvalid
end Aperture.Cache
