import Lean
namespace C1Interpolation
universe u
variable {α : Type u}
variable (op : α → α → α)
local infixl:70 " ⋆ " => op
variable (ld : ∀ a b c : α, op a (op b c) = op (op a b) (op a c))

def leftIter (a : α) : Nat → α → α
  | 0, z => z
  | n+1, z => a ⋆ leftIter a n z

def uword (x : α) (n : Nat) : α := leftIter op x n x

include ld in
theorem leftIter_hom (a : α) (n : Nat) (b c : α) :
    leftIter op a n (b ⋆ c) = leftIter op a n b ⋆ leftIter op a n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a ⋆ leftIter op a n (b ⋆ c) =
      (a ⋆ leftIter op a n b) ⋆ (a ⋆ leftIter op a n c)
    rw [ih, ld]

theorem uword_succ (x : α) (n : Nat) :
    uword op x (n+1) = x ⋆ uword op x n := rfl

include ld in
theorem square_uword (x : α) (n : Nat) :
    uword op x n ⋆ uword op x n = uword op x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [uword_succ op x n, ← ld, ih]
    rfl

-- Descending pass: rotate the repeated left generator into the first sibling.
include ld in
theorem descending (x z : α) (m : Nat) :
    leftIter op x (m+1) z = uword op x m ⋆ leftIter op x m z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change x ⋆ leftIter op x (m+1) z =
      (x ⋆ uword op x m) ⋆ (x ⋆ leftIter op x m z)
    rw [ih, ld]

-- Ascending pass: move one initial sibling across a repeated block.
include ld in
theorem ascending (a x z : α) (m : Nat) :
    a ⋆ leftIter op x m z = leftIter op (a ⋆ x) m (a ⋆ z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change a ⋆ (x ⋆ leftIter op x m z) =
      (a ⋆ x) ⋆ leftIter op (a ⋆ x) m (a ⋆ z)
    rw [ld, ih]

def baseRoot (x : α) (m : Nat) : α :=
  leftIter op (uword op x m ⋆ x) m (uword op x m)
def basePreimage (x : α) (m : Nat) : α :=
  leftIter op (uword op x m ⋆ x) m x

include ld in
theorem root_divides (x : α) (m : Nat) :
    baseRoot op x m ⋆ basePreimage op x m = uword op x (m+1) := by
  unfold baseRoot basePreimage uword
  rw [← leftIter_hom op ld, ← ascending op ld]
  exact (descending op ld x x m).symm

inductive Term where
  | x
  | app (a b : Term)
def Term.eval (x : α) : Term → α
  | .x => x
  | .app a b => Term.eval x a ⋆ Term.eval x b
def Term.depth : Term → Nat
  | .x => 0
  | .app a b => 1 + max a.depth b.depth
def herring : Nat → Term
  | 0 => .x
  | n+1 => .app .x (herring n)

theorem eval_herring (x : α) (n : Nat) :
    Term.eval op x (herring n) = uword op x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [herring, Term.eval, ih, uword_succ]

theorem depth_herring (n : Nat) : (herring n).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [herring, Term.depth, ih, Nat.add_comm]

include ld in
theorem depth_absorb (x : α) (t : Term) (k : Nat) (hk : t.depth ≤ k) :
    Term.eval op x t ⋆ uword op x k = uword op x (k+1) := by
  induction k generalizing t with
  | zero =>
    cases t with
    | x => rfl
    | app a b => simp [Term.depth] at hk
  | succ k ih =>
    cases t with
    | x => rfl
    | app a b =>
      have ha : a.depth ≤ k := by
        simp [Term.depth] at hk
        omega
      have hb : b.depth ≤ k := by
        simp [Term.depth] at hk
        omega
      have ea := ih a ha
      have eb := ih b hb
      change (Term.eval op x a ⋆ Term.eval op x b) ⋆ uword op x (k+1) = _
      calc
        _ = (Term.eval op x a ⋆ Term.eval op x b) ⋆
            (Term.eval op x a ⋆ uword op x k) := by rw [ea]
        _ = Term.eval op x a ⋆ (Term.eval op x b ⋆ uword op x k) := (ld _ _ _).symm
        _ = Term.eval op x a ⋆ uword op x (k+1) := by rw [eb]
        _ = uword op x (k+2) := by
          rw [← square_uword op ld x k, ld, ea, square_uword op ld]

include ld in
theorem iter_absorb (x : α) (t : Term) (k n : Nat) (hk : t.depth ≤ k) :
    leftIter op (Term.eval op x t) n (uword op x k) = uword op x (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Term.eval op x t ⋆ leftIter op (Term.eval op x t) n (uword op x k) = _
    rw [ih]
    exact depth_absorb op ld x t (k+n) (by omega)

include ld in
theorem root_squares (x : α) (m : Nat) :
    baseRoot op x m ⋆ baseRoot op x m = uword op x (2*m+1) := by
  unfold baseRoot
  rw [← leftIter_hom op ld, square_uword op ld]
  let t : Term := .app (herring m) .x
  have ht : Term.eval op x t = uword op x m ⋆ x := by
    simp [t, Term.eval, eval_herring]
  have hd : t.depth ≤ m+1 := by
    simp [t, Term.depth, depth_herring, Nat.add_comm]
  rw [← ht, iter_absorb op ld x t (m+1) m hd]
  congr 1
  omega

include ld in
theorem fixed_stage (x : α) (m : Nat) :
    ∃ r c : α, r ⋆ c = uword op x (m+1) ∧ r ⋆ r = uword op x (2*m+1) :=
  ⟨_, _, root_divides op ld x m, root_squares op ld x m⟩
#print axioms fixed_stage
section Chain
variable (g : Nat → α)
variable (gs : ∀ i, g i = op (g (i+1)) (g (i+1)))

include ld gs in
theorem stage_shift (i n : Nat) :
    uword op (g (i+n)) n = g i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [← square_uword op ld]
    have h := ih (i+1)
    rw [show i+(n+1)=i+1+n by omega, h]
    exact (gs i).symm

include ld gs in
theorem ordered_base (i j : Nat) (hij : i ≤ j) :
    ∃ r c : α, r ⋆ r = g i ∧ r ⋆ c = g j := by
  let m := j-i
  let k := i + (2*m+1)
  obtain ⟨r,c,hd,hs⟩ := fixed_stage op ld (g k) m
  have es : uword op (g k) (2*m+1) = g i := stage_shift op ld g gs i _
  have ed : uword op (g k) (m+1) = g j := by
    have he : k = j+(m+1) := by dsimp [k,m]; omega
    rw [he]
    exact stage_shift op ld g gs j _
  exact ⟨r,c,hs.trans es,hd.trans ed⟩

include ld in
theorem eval_left_hom (r x : α) (t : Term) :
    r ⋆ Term.eval op x t = Term.eval op (r ⋆ x) t := by
  induction t with
  | x => rfl
  | app a b ia ib =>
    change r ⋆ (Term.eval op x a ⋆ Term.eval op x b) =
      Term.eval op (r ⋆ x) a ⋆ Term.eval op (r ⋆ x) b
    rw [ld, ia, ib]

include ld in
theorem uword_left_hom (r x : α) (n : Nat) :
    r ⋆ uword op x n = uword op (r ⋆ x) n := by
  rw [← eval_herring op x n, eval_left_hom op ld, eval_herring]

-- Cofinality is an explicit presentation hypothesis, satisfied by a
-- direct limit of cyclic stages. No freeness/cancellation assumption here.
variable (cofinal : ∀ (a : α) (j : Nat),
  ∃ k : Nat, j ≤ k ∧ ∃ t : Term, Term.eval op (g k) t = a)

include ld gs cofinal in
theorem word_interpolation (w : Term) (i j : Nat) (hij : i ≤ j) :
    ∃ r c : α, r ⋆ r = Term.eval op (g i) w ∧ r ⋆ c = g j := by
  induction w generalizing j with
  | x => exact ordered_base op ld g gs i j hij
  | app u v iu iv =>
    obtain ⟨ru,cu,hu,huRange⟩ := iu j hij
    obtain ⟨k,hjk,t,ht⟩ := cofinal cu j
    obtain ⟨rv,cv,hv,hvRange⟩ := iv k (by omega)
    have hc : rv ⋆ Term.eval op cv t = cu := by
      rw [eval_left_hom op ld, hvRange, ht]
    have hgi : ru ⋆ uword op cu (j-i) = g i := by
      rw [uword_left_hom op ld, huRange]
      have he : j = i+(j-i) := by omega
      rw [he]
      -- rewriting j can also rewrite the index j-i; normalize it explicitly.
      have hsub : i+(j-i)-i = j-i := by omega
      rw [hsub]
      exact stage_shift op ld g gs i _
    have hvr : ru ⋆ Term.eval op (uword op cu (j-i)) v =
        Term.eval op (g i) v := by
      rw [eval_left_hom op ld, hgi]
    refine ⟨ru ⋆ rv, ru ⋆ Term.eval op cv t, ?_, ?_⟩
    · change (ru ⋆ rv) ⋆ (ru ⋆ rv) =
          Term.eval op (g i) u ⋆ Term.eval op (g i) v
      calc
        _ = ru ⋆ (rv ⋆ rv) := (ld _ _ _).symm
        _ = ru ⋆ Term.eval op (g i) v := by rw [hv]
        _ = (ru ⋆ ru) ⋆ Term.eval op (g i) v := by
          -- Use the range hypothesis for this right operand.
          rw [← hvr, ld]
        _ = _ := by rw [hu]
    · rw [← ld, hc, huRange]

include ld gs cofinal in
theorem shared_square_root (a b : α) :
    ∃ r c : α, r ⋆ r = a ∧ r ⋆ c = b := by
  obtain ⟨i,_,w,hw⟩ := cofinal a 0
  obtain ⟨j,hij,t,ht⟩ := cofinal b i
  obtain ⟨r,c,hs,hr⟩ := word_interpolation op ld g gs cofinal w i j hij
  refine ⟨r,Term.eval op c t,hs.trans hw,?_⟩
  rw [eval_left_hom op ld, hr, ht]

#print axioms shared_square_root
-- A weak coverage hypothesis (every element lies in some stage)
-- implies the stronger cofinal form used above.
def Term.subst (q : Term) : Term → Term
  | .x => q
  | .app u v => .app (Term.subst q u) (Term.subst q v)

theorem eval_subst (x : α) (q t : Term) :
    Term.eval op x (Term.subst q t) = Term.eval op (Term.eval op x q) t := by
  induction t with
  | x => rfl
  | app a b ia ib => simp [Term.subst, Term.eval, ia, ib]

include ld gs in
theorem cofinal_of_coverage
    (coverage : ∀ a : α, ∃ k : Nat, ∃ t : Term, Term.eval op (g k) t = a) :
    ∀ (a : α) (j : Nat), ∃ k : Nat, j ≤ k ∧
      ∃ t : Term, Term.eval op (g k) t = a := by
  intro a j
  obtain ⟨l,t,ht⟩ := coverage a
  let k := max l j
  have hl : l ≤ k := Nat.le_max_left _ _
  have hj : j ≤ k := Nat.le_max_right _ _
  have hshift : uword op (g k) (k-l) = g l := by
    have he : l+(k-l) = k := by omega
    have hs := stage_shift op ld g gs l (k-l)
    rw [he] at hs
    exact hs
  refine ⟨k,hj,Term.subst (herring (k-l)) t,?_⟩
  rw [eval_subst, eval_herring, hshift, ht]

include ld gs in
theorem shared_square_root_of_coverage
    (coverage : ∀ a : α, ∃ k : Nat, ∃ t : Term, Term.eval op (g k) t = a)
    (a b : α) : ∃ r c : α, r ⋆ r = a ∧ r ⋆ c = b :=
  shared_square_root op ld g gs (cofinal_of_coverage op ld g gs coverage) a b

#print axioms depth_absorb
#print axioms root_divides
#print axioms root_squares
#print axioms shared_square_root_of_coverage
end Chain
end C1Interpolation

