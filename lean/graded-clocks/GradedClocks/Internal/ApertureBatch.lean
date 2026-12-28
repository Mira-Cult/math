import GradedClocks.Internal.ApertureRank
namespace Aperture.Batch
open Tree
abbrev Oracle := Nat → Nat
abbrev Task := Oracle → Nat
abbrev History := List Nat

def Agrees (P : History) (f g : Oracle) := ∀ i ∈ P, f i = g i

-- The branch name supplies only the cells in B outside P. Duplicate
-- names for the same answer vector must describe the same residual tree.
def extend (P : History) (f g : Oracle) : Oracle := fun i => if i ∈ P then f i else g i

inductive Solves (task : Task) : History → Oracle → Tree Oracle → Prop where
  | done {P f} (v : Nat) (ok : ∀ g, Agrees P f g → task g = v) : Solves task P f .leaf
  | round {P f} (B : History) (next : Oracle → Tree Oracle)
      (locality : ∀ g h, Agrees B (extend P f g) (extend P f h) → next g = next h)
      (cont : ∀ g, Solves task (B ++ P) (extend P f g) (next g)) :
      Solves task P f (.node next)

structure Codec where
  pair : Nat → Nat → Nat
  fst : Nat → Nat
  snd : Nat → Nat
  left : ∀ i j, fst (pair i j) = i
  right : ∀ i j, snd (pair i j) = j
  inv : ∀ r, pair (fst r) (snd r) = r

variable (C : Codec)

theorem fresh (P : History) (i : Nat) : ∃ j, C.pair i j + 1 ∉ P := by
  suffices ∀ n, ∃ j ≥ n, C.pair i j + 1 ∉ P by
    obtain ⟨j,_,hj⟩ := this 0
    exact ⟨j,hj⟩
  induction P with
  | nil => exact fun n => ⟨n,Nat.le_refl _,by simp⟩
  | cons a P ih =>
    intro n
    obtain ⟨j,hj,out⟩ := ih (n + C.snd (a-1) + 1)
    refine ⟨j,by omega,?_⟩
    simp only [List.mem_cons]
    rintro (rfl|h)
    · simp [C.right] at hj; omega
    · exact out h

abbrev Output := Nat → Nat → Nat

def bit (_ r : Nat) := C.snd r % 2
def receipt (a r : Nat) := C.pair a r + 1

def Separates (out : Output) :=
  ∀ a i, out a (C.pair i 0) ≠ out a (C.pair i 1)

theorem bitSep : Separates C (bit C) := by
  intro a i
  simp [bit,C.right]

theorem receiptSep : Separates C (receipt C) := by
  intro a i e
  have h := congrArg C.snd (congrArg C.snd (Nat.succ.inj e))
  simp [C.right] at h

def path (out : Output) : Tree Nat → Nat → Nat → Task
  | .leaf, _, s, _ => s
  | .node f, a, _, g =>
    let r := g a
    path out (f (C.fst r)) (r+1) (out a r) g

variable {C} {P : History} {f g h : Oracle} {a : Nat}

theorem restrict {B : History} (e : Agrees (B ++ P) (extend P f g) h) :
    Agrees P f h := by
  intro i hi
  simpa [extend,hi] using e i (List.mem_append_right _ hi)

theorem fixed {B : History} (e : Agrees (B ++ P) (extend P f g) h)
    (ha : a ∈ B) (new : a ∉ P) : h a = g a := by
  simpa [extend,new] using (e a (List.mem_append_left _ ha)).symm

theorem change {out : Output} (sep : Separates C out) (t : Tree Nat)
    (nonleaf : t ≠ .leaf) (new : a ∉ P) (f : Oracle) (s : Nat) :
    ∃ g h, Agrees P f g ∧ Agrees P f h ∧ path C out t a s g ≠ path C out t a s h := by
  induction t generalizing a P f s with
  | leaf => contradiction
  | node k ih =>
    by_cases stop : k 0 = .leaf
    · refine ⟨extend P f (fun _ => C.pair 0 0), extend P f (fun _ => C.pair 0 1),
        fun i hi => by simp [extend,hi], fun i hi => by simp [extend,hi], ?_⟩
      simpa [path,extend,new,C.left,stop] using sep a 0
    obtain ⟨j,hj⟩ := fresh C (a::P) 0
    let r := C.pair 0 j
    obtain ⟨g,h,eg,eh,ne⟩ := ih 0 stop hj (extend P f (fun _ => r)) (out a r)
    have g0 : g a = r := fixed (B := [a]) eg (by simp) new
    have h0 : h a = r := fixed (B := [a]) eh (by simp) new
    refine ⟨g,h,restrict (B := [a]) eg,restrict (B := [a]) eh,?_⟩
    simpa [path,g0,h0,r,C.left] using ne

theorem lower {out : Output} (sep : Separates C out) {task : Task} {strategy : Tree Oracle}
    (sol : Solves task P f strategy) (t : Tree Nat) (s : Nat) (new : a ∉ P)
    (eq : ∀ h, Agrees P f h → task h = path C out t a s h) : t ≼ strategy := by
  induction sol generalizing t a s with
  | @done P f v ok =>
    cases t with
    | leaf => trivial
    | node k =>
      obtain ⟨g,h,eg,eh,ne⟩ := change sep (.node k) (by simp) new f s
      exact False.elim (ne (by rw [← eq g eg, ← eq h eh, ok g eg, ok h eh]))
  | @round P f B next _ _ ih =>
    by_cases seen : a ∈ B
    · cases t with
      | leaf => trivial
      | node k =>
        intro i
        obtain ⟨j,hj⟩ := fresh C (B ++ P) i
        let r := C.pair i j
        refine ⟨fun _ => r, ih (fun _ => r) (k i) (out a r) hj ?_⟩
        intro h eh
        have ha : h a = r := fixed eh seen new
        rw [eq h (restrict eh)]
        simp [path,ha,r,C.left]
    · have sub := ih f t s (a := a) (by simp [new,seen]) (fun h e => eq h (restrict e))
      exact Tree.trans sub (child next f)

-- A direct strategy uses one cell per internal node. Canonicalizing the
-- branch name to a constant prevents accidental inspection of other cells.
def direct (C : Codec) : Tree Nat → History → Oracle → Nat → Tree Oracle
  | .leaf, _, _, _ => .leaf
  | .node k, P, f, a => .node fun g =>
    let r := extend P f g a
    direct C (k (C.fst r)) (a::P) (extend P f (fun _ => r)) (r+1)

theorem directBound (C : Codec) (t : Tree Nat) :
    direct C t P f a ≼ t := by
  induction t generalizing P f a with
  | leaf => trivial
  | node k ih =>
    intro g
    exact ⟨_,ih (C.fst (extend P f g a))⟩

theorem Solves.congr {task : Task} {strategy : Tree Oracle}
    (sol : Solves task P f strategy) (e : Agrees P f g) : Solves task P g strategy := by
  cases sol with
  | done v ok =>
    exact .done v fun h eh => ok h fun i hi => (e i hi).trans (eh i hi)
  | round B next loc cont =>
    have same (h) : extend P f h = extend P g h := by
      funext i
      unfold extend
      split
      · exact e _ ‹_›
      · rfl
    exact .round B next (by simpa only [same] using loc) (by simpa only [same] using cont)

theorem directSolves (C : Codec) (out : Output) (t : Tree Nat) (s : Nat)
    {task : Task} (eq : ∀ h, Agrees P f h → task h = path C out t a s h) :
    Solves task P f (direct C t P f a) := by
  induction t generalizing P f a s with
  | leaf => exact .done s eq
  | node k ih =>
    rw [direct]
    apply Solves.round [a]
    · intro g h e
      dsimp
      rw [e a (by simp)]
    intro g
    let r := extend P f g a
    apply Solves.congr (f := extend P f (fun _ => r))
    · apply ih (C.fst r) (out a r)
      intro h eh
      have ha : h a = r := by
        rw [← eh a (by simp)]
        simp [extend,r]
        grind
      rw [eq h (restrict (B := [a]) eh)]
      simp only [path,ha,r]
    · intro i hi
      simp only [List.singleton_append,List.mem_cons] at hi
      rcases hi with rfl|h
      · simp [extend,r]
        grind
      · simp [extend,h]

def Optimal (task : Task) (t : Tree Nat) :=
  (∃ strategy, Solves task [] (fun _ => 0) strategy ∧ strategy ≼ t) ∧
  (∀ strategy, Solves task [] (fun _ => 0) strategy → t ≼ strategy)

theorem exactPath {out : Output} (sep : Separates C out) (t : Tree Nat) :
    Optimal (path C out t 0 0) t :=
  ⟨⟨_, directSolves C out t 0 (fun _ _ => rfl), directBound C t⟩,
   fun _ sol => lower sep sol t 0 (a := 0) (by simp) (fun _ _ => rfl)⟩

theorem optimalBit (C : Codec) (t : Tree Nat) : Optimal (path C (bit C) t 0 0) t := exactPath (bitSep C) t
theorem optimalReceipt (C : Codec) (t : Tree Nat) : Optimal (path C (receipt C) t 0 0) t := exactPath (receiptSep C) t
#print axioms exactPath
end Aperture.Batch
