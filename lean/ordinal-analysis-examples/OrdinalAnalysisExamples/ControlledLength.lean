import Std

/-!
Search terms · controlled descent | omega squared | sharp length function |
lexicographic ranking | coefficient bound | extremal path

Path n s i j q starts at time s with label omega*i+j and stops just
before time q. Both coefficients are bounded at every time. The upper
proof uses a numerical potential, independently of the block argument.
-/

set_option autoImplicit false
set_option warningAsError true

namespace OrdinalAnalysisExamples.ControlledLength

inductive Path (n : Nat) : Nat → Nat → Nat → Nat → Prop where
  | stop {s i j : Nat} (left : i ≤ n+s) (right : j ≤ n+s) : Path n s i j (s+1)
  | step {s i j k l q : Nat} (left : i ≤ n+s) (right : j ≤ n+s)
      (drops : k < i ∨ k = i ∧ l < j) (tail : Path n (s+1) k l q) :
      Path n s i j q

def potential (n s i j : Nat) := (n+s+j+2) * 2^i

variable {n s i j k l q : Nat}

theorem allowed (p : Path n s i j q) : i ≤ n+s ∧ j ≤ n+s := by
  cases p <;> constructor <;> assumption

theorem monotonePow {a b : Nat} (ab : a ≤ b) : 2^a ≤ 2^b := by
  induction ab with
  | refl => exact Nat.le_refl _
  | step _ h => rw [Nat.pow_succ]; omega

theorem stepBound (e : k < i ∨ k = i ∧ l < j) (hl : l ≤ n+(s+1)) :
    potential n (s+1) k l ≤ potential n s i j := by
  unfold potential
  rcases e with hk | ⟨rfl, hj⟩
  · calc
      _ ≤ ((n+s+j+2)*2) * 2^k := Nat.mul_le_mul_right _ (by omega)
      _ = (n+s+j+2) * 2^(k+1) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2^k)]
      _ ≤ _ := Nat.mul_le_mul_left _ (monotonePow hk)
  · exact Nat.mul_le_mul_right _ (by omega)

theorem upper (p : Path n s i j q) : q + n + 1 ≤ potential n s i j := by
  induction p with
  | @stop s i j _ _ =>
    have h := Nat.mul_le_mul_left (n+s+j+2) (monotonePow (Nat.zero_le i))
    simp only [Nat.pow_zero, Nat.mul_one] at h
    unfold potential
    omega
  | step _ _ drops tail ih =>
    exact Nat.le_trans ih (stepBound drops (allowed tail).2)

theorem attain (n i j s : Nat) (hi : i ≤ n+s) (hj : j ≤ n+s) :
    ∃ q, Path n s i j q ∧ q + n + 1 = potential n s i j := by
  cases j with
  | succ j =>
    obtain ⟨q, p, e⟩ := attain n i j (s+1) (by omega) (by omega)
    refine ⟨q, .step hi hj (Or.inr ⟨rfl, Nat.lt_succ_self _⟩) p, ?_⟩
    rw [e]
    unfold potential
    rw [show n+(s+1)+j+2 = n+s+(j+1)+2 by omega]
  | zero =>
    cases i with
    | zero =>
      refine ⟨_, .stop hi hj, ?_⟩
      simp only [potential, Nat.pow_zero, Nat.mul_one]
      omega
    | succ i =>
      obtain ⟨q, p, e⟩ := attain n i (n+(s+1)) (s+1) (by omega) (by omega)
      refine ⟨q, .step hi hj (Or.inl (Nat.lt_succ_self _)) p, ?_⟩
      rw [e]
      unfold potential
      rw [show n+(s+1)+(n+(s+1))+2 = (n+s+0+2)*2 by omega,
          Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2^i)]
termination_by (i,j)


def bound (n : Nat) := (n+1) * (2^(n+1)-1)

theorem identity (n : Nat) : bound n + n + 1 = potential n 0 n n := by
  have one : 1 ≤ 2^(n+1) := monotonePow (Nat.zero_le _)
  unfold bound potential
  calc
    _ = (n+1) * ((2^(n+1)-1)+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ = (n+1) * 2^(n+1) := by rw [Nat.sub_add_cancel one]
    _ = _ := by
      rw [Nat.pow_succ, Nat.mul_comm (2^n) 2, ← Nat.mul_assoc]
      rw [show (n+1)*2 = n+0+n+2 by omega]

theorem sharp (n : Nat) :
    (∀ i j q, Path n 0 i j q → q ≤ bound n) ∧ Path n 0 n n (bound n) := by
  constructor
  · intro i j q p
    obtain ⟨hi,hj⟩ := allowed p
    have cap : potential n 0 i j ≤ potential n 0 n n := by
      unfold potential
      apply Nat.le_trans (Nat.mul_le_mul_left _ (monotonePow (by omega : i ≤ n)))
      exact Nat.mul_le_mul_right _ (by omega)
    have := Nat.le_trans (upper p) cap
    rw [← identity] at this
    omega
  · obtain ⟨t,p,e⟩ := attain n n n 0 (by omega) (by omega)
    rw [← identity] at e
    have eq : t = bound n := by omega
    exact eq ▸ p

/-- Literal decreasing coefficients of ω*i+j. The order is the
lexicographic order on the two natural coefficients. -/
abbrev Label := Nat×Nat
def drops (child parent : Label) : Prop :=
  child.1 < parent.1 ∨ child.1=parent.1 ∧ child.2<parent.2

/-- Finite runs with each state counted once, including both endpoints.
The time parameter is the time of the first state of this list. -/
def controlled (n s : Nat) : List Label→Prop
  | []=>True
  | a::xs=>a.1≤n+s ∧ a.2≤n+s ∧
    (match xs with | []=>True | b::_=>drops b a) ∧ controlled n (s+1) xs

/-- Literal coefficient bound at time s+k and strict decrease on every
adjacent pair. The default value is never used at an out-of-range index. -/
def indexed (n s : Nat) (xs : List Label) : Prop :=
  (∀ k<xs.length, (xs.getD k (0,0)).1≤n+s+k ∧ (xs.getD k (0,0)).2≤n+s+k) ∧
    ∀ k, k+1<xs.length → drops (xs.getD (k+1) (0,0)) (xs.getD k (0,0))

theorem indexedIff (n s : Nat) (xs : List Label) :
    indexed n s xs ↔ controlled n s xs := by
  induction xs generalizing s with
  | nil=>simp [indexed,controlled]
  | cons a xs ih=>
    constructor
    · rintro ⟨h,hd⟩
      have ha := h 0 (by simp)
      refine ⟨?_,?_,?_,?_⟩
      · simpa using ha.1
      · simpa using ha.2
      · cases xs with
        | nil=>trivial
        | cons b ys=>exact hd 0 (by simp)
      · apply (ih (s+1)).mp
        constructor
        · intro k hk
          have e:=h (k+1) (by simp;omega)
          simp only [List.getD_cons_succ] at e
          rw [show n+s+(k+1)=n+(s+1)+k by omega] at e
          exact e
        · intro k hk
          have e:=hd (k+1) (by simp;omega)
          exact e
    · rintro ⟨hi,hj,hd,ht⟩
      obtain ⟨hb,hb'⟩ := (ih (s+1)).mpr ht
      constructor
      · intro k hk
        cases k with
        | zero=>simpa using And.intro hi hj
        | succ k=>
          have e:=hb k (by simp at hk;omega)
          simp only [List.getD_cons_succ]
          rw [show n+s+(k+1)=n+(s+1)+k by omega]
          exact e
      · intro k hk
        cases k with
        | zero=>
          cases xs with
          | nil=>simp at hk
          | cons b ys=>exact hd
        | succ k=>exact hb' k (by simp at hk;omega)

theorem pathOfControlled {n s : Nat} (a : Label) (xs : List Label)
    (h : controlled n s (a::xs)) : Path n s a.1 a.2 (s+(a::xs).length) := by
  induction xs generalizing s a with
  | nil=>exact .stop h.1 h.2.1
  | cons b xs ih=>
    have t:=ih b (s:=s+1) h.2.2.2
    have e : s+1+(b::xs).length=s+(a::b::xs).length := by simp;omega
    rw [e] at t
    exact .step h.1 h.2.1 h.2.2.1 t

theorem controlledOfPath {n s i j q : Nat} (p : Path n s i j q) :
    ∃ xs : List Label, xs.head?=some (i,j) ∧ controlled n s xs ∧ s+xs.length=q := by
  induction p with
  | @stop s i j hi hj=>exact ⟨[(i,j)],rfl,⟨hi,hj,trivial,trivial⟩,rfl⟩
  | @step s i j k l q hi hj e t ih=>
    obtain ⟨xs,hx,hc,he⟩:=ih
    cases xs with
    | nil=>contradiction
    | cons b bs=>
      have eq : b=(k,l):=Option.some.inj hx
      subst b
      exact ⟨(i,j)::(k,l)::bs,rfl,⟨hi,hj,e,hc⟩,by simp at he ⊢;omega⟩

/-- Article 1 Proposition 4.4, with the actual indexed finite-run
statement and an extremal list at every initial norm, including 0 and 1. -/
theorem sharpLength (n : Nat) :
    (∀ xs : List Label, indexed n 0 xs → xs.length≤(n+1)*(2^(n+1)-1)) ∧
    ∃ xs : List Label, indexed n 0 xs ∧ xs.head?=some (n,n) ∧
      xs.length=(n+1)*(2^(n+1)-1) := by
  obtain ⟨hi,he⟩ := sharp n
  constructor
  · intro xs h
    cases xs with
    | nil=>simp
    | cons a xs=>
      have b:=hi _ _ _ (pathOfControlled a xs ((indexedIff n 0 _).mp h))
      simpa [bound] using b
  · obtain ⟨xs,hx,hc,he⟩ := controlledOfPath he
    exact ⟨xs,(indexedIff n 0 xs).mpr hc,hx,by simpa [bound] using he⟩

#print axioms indexedIff
#print axioms sharpLength

#print axioms upper
#print axioms attain
#print axioms sharp

end OrdinalAnalysisExamples.ControlledLength
