import ApertureBridge
import ApertureWord

/-! External Kleene–Brouwer comparison of the independently justified
clock. Histories are in chronological order here. Invalid codes come first. -/
namespace Aperture.KB
open Tree Descent Bridge Batch

def valid : Tree Nat → Word → Bool
  | _, [] => true
  | .leaf, _::_ => false
  | .node k, i::w => valid (k i) w

def before : Word → Word → Bool
  | [], _ => false
  | _::_, [] => true
  | i::u, j::v => i < j || (i == j && before u v)

theorem irr (u : Word) : before u u = false := by
  induction u <;> simp_all [before]

theorem linear (u v : Word) : u = v ∨ before u v ∨ before v u := by
  induction u generalizing v with
  | nil => cases v <;> simp [before]
  | cons i u ih =>
    cases v with
    | nil => simp [before]
    | cons j v =>
      specialize ih v
      simp [before]
      grind

theorem chain {u v w : Word} (a : before u v) (b : before v w) : before u w := by
  induction u generalizing v w with
  | nil => contradiction
  | cons i u ih =>
    cases v with
    | nil => contradiction
    | cons j v =>
      cases w with
      | nil => rfl
      | cons k w =>
        simp [before] at a b ⊢
        rcases a with a|⟨rfl,a⟩ <;> rcases b with b|⟨rfl,b⟩
        · exact .inl (by omega)
        · exact .inl a
        · exact .inl b
        · exact .inr ⟨rfl,ih a b⟩

def Pred (t : Tree Nat) (u v : Word) := valid t u ∧ before u v

theorem accessible (t : Tree Nat) : ∀ u, valid t u → Acc (Pred t) u := by
  induction t with
  | leaf =>
    intro u hu
    cases u with
    | cons => contradiction
    | nil =>
      constructor
      rintro (_|⟨i,u⟩) ⟨hv,e⟩ <;> contradiction
  | node k sub =>
    have all (i : Nat) : ∀ w, valid (k i) w → Acc (Pred (.node k)) (i::w) := by
      induction i using Nat.strongRecOn with
      | ind i earlier =>
        intro w hw
        have acc := sub i w hw
        induction acc with
        | intro w _ ih =>
          constructor
          rintro (_|⟨j,v⟩) ⟨hv,e⟩
          · contradiction
          simp [before] at e
          rcases e with lt|⟨rfl,b⟩
          · exact earlier j lt v hv
          · exact ih v ⟨hv,b⟩ hv
    rintro (_|⟨i,u⟩) h
    · constructor
      rintro (_|⟨i,u⟩) ⟨hv,e⟩
      · contradiction
      exact all i u hv
    · exact all i u h

theorem small (n : Nat) : (decode n).2 < n+1 := by
  have h := encoded n
  unfold encode at h
  omega

def unpack : Nat → Word
  | 0 => []
  | n+1 => (decode n).1 :: unpack (decode n).2
termination_by n => n
decreasing_by exact small _

theorem pack_unpack (n : Nat) : pack (unpack n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [unpack,pack]
    | succ n => rw [unpack,pack,ih _ (small n),encoded]

theorem unpack_pack (w : Word) : unpack (pack w) = w := by
  induction w with
  | nil => rw [pack,unpack]
  | cons i w ih => simp [pack,unpack,decoded,ih]

def earlier (t : Tree Nat) (i j : Nat) : Bool :=
  if valid t (unpack i) then valid t (unpack j) && before (unpack i) (unpack j)
  else valid t (unpack j) || i < j

theorem wf (t : Tree Nat) : WellFounded (fun i j => earlier t i j = true) := by
  have bad (n) (hn : valid t (unpack n) = false) : Acc (fun i j => earlier t i j = true) n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      constructor
      intro m hm
      simp [earlier,hn] at hm
      exact ih m hm.2 hm.1
  constructor
  intro n
  cases e : valid t (unpack n) with
  | false => exact bad n e
  | true =>
    -- Keep the word and its numerical name synchronized.
    suffices ∀ w, Acc (Pred t) w → ∀ m, unpack m = w → Acc (fun i j => earlier t i j = true) m by
      exact this _ (accessible t (unpack n) (by assumption)) n rfl
    intro u au
    induction au with
    | intro u _ ih =>
      intro m hm
      constructor
      intro j hj
      cases b : valid t (unpack j) with
      | false => exact bad j b
      | true =>
        simp [earlier,b,hm] at hj
        exact ih _ ⟨b,hj.2⟩ j rfl

def order (t : Tree Nat) : Order where
  lt i j := earlier t i j = true
  test := fun _ _ => inferInstanceAs (Decidable (_ = true))
  irrefl := by
    intro i
    simp [earlier,irr]
  trans := by
    intro i j k h e
    cases hi : valid t (unpack i) <;> cases hj : valid t (unpack j) <;>
      cases hk : valid t (unpack k) <;> simp [earlier,hi,hj,hk] at *
    · omega
    · exact chain h e
  total := by
    intro i j
    cases hi : valid t (unpack i) <;> cases hj : valid t (unpack j) <;>
      simp [earlier,hi,hj]
    · omega
    · rcases linear (unpack i) (unpack j) with eq|a|b
      · left; simpa [pack_unpack] using congrArg pack eq
      · exact .inr (.inl a)
      · exact .inr (.inr b)
  wf := wf t

theorem earlierExtension (w : Word) (i : Nat) : before (w ++ [i]) w = true := by
  induction w <;> simp_all [before]

def label (p : Word) := pack p.reverse

theorem labels (t : Tree Nat) : Labels (order t) label t [] := by
  suffices ∀ s : Tree Nat, ∀ p : Word,
      (∀ w, valid t (p.reverse ++ w) = valid s w) → Labels (order t) label s p from
    this t [] fun _ => rfl
  intro s
  induction s with
  | leaf => exact fun _ _ => True.intro
  | node k ih =>
    intro p h i
    constructor
    · have e := h []
      simp [valid] at e
      change earlier t (label (i::p)) (label p) = true
      simp [label,earlier,unpack_pack,h,e,valid,earlierExtension]
    · apply ih i (i::p)
      intro w
      simp [h,valid]

-- Internal target specialized to the explicit KB relation. The concrete
-- compiler and the separate proof obligation are in ApertureCalibration.
def ProvesKB (rep : Representation) :=
  ∀ d, ∃ i : Input rep, ∀ y x, test i.code y x =
    (if (order (Q true d)).lt y x then 1 else 0)

theorem internal {rep} (kb : ProvesKB rep) : Internal rep := by
  intro d
  obtain ⟨i,hi⟩ := kb d
  exact ⟨⟨i,order (Q true d),hi⟩,label,labels _⟩

#print axioms wf
#print axioms internal
end Aperture.KB
