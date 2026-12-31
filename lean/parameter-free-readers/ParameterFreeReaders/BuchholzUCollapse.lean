import ParameterFreeReaders.BuchholzRelativeExpansion
set_option autoImplicit false
universe u
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz
variable {X : Type u}

/-- U_n(X) is the relative legal word type. The full operator has these
blocks in increasing order, each followed by a separator. -/
structure Label (r : X→X→Prop) where
  n : Nat
  positive : 0<n
  data : Option (Word X)
  valid : ∀ a, data=some a → Legal n r a

def Label.tag {r : X→X→Prop} (l : Label r) : Nat :=
  match l.data with
  | some _ => 2*l.n+1
  | none => 2*l.n+2

def Label.support {r : X→X→Prop} (l : Label r) : List X :=
  match l.data with
  | some a => Support a
  | none => []

def Label.before {r : X→X→Prop} (l m : Label r) : Prop :=
  l.tag<m.tag ∨ (l.n=m.n ∧ ∃ a b, l.data=some a ∧ m.data=some b ∧ Before r a b)

structure Collapse (r : X→X→Prop) where
  theta : Label r→X
  support_lt : ∀ l x, x∈l.support → r x (theta l)
  compare_lt : ∀ l m, l.before m → (∀ x∈l.support, r x (theta m)) → r (theta l) (theta m)

abbrev PrincipalArg := {a : Term // Buchholz.Legal (D 0 a)}
def argLT (a b : PrincipalArg) : Prop := LT a.val b.val

private theorem G_legal (j : Nat) (t : Term) (ht : Buchholz.Legal t) :
    ∀ q∈G j t, Buchholz.Legal q := by
  induction t with
  | zero => simp [G]
  | cons i a t ia it =>
    intro q hq
    simp only [G,List.mem_append] at hq
    rcases hq with hq|hq
    · split at hq
      · simp at hq
      · rcases List.mem_cons.mp hq with rfl|hq
        · exact ht.1
        · exact ia ht.1 _ hq
    · exact it ht.2.1 _ hq

private theorem gen_empty {n j : Nat} (hj : n<j) (w : Word X) (h : Bounds n w) : gen j w=[] := by
  induction w with
  | zero => rfl
  | atom x t it => exact it h
  | pos i a t ia it =>
    simp [gen,show i<j from Nat.lt_of_le_of_lt h.1.2 hj,it h.2.2]

def outerBound (n : Nat) : Term→Prop
  | .zero => True
  | .cons i _ t => i≤n ∧ outerBound n t

private theorem outer_expand (f : X→Term) (n : Nat) (w : Word X) (h : Bounds n w) :
    outerBound n (expand f w) := by
  induction w with
  | zero => trivial
  | atom x t it => exact ⟨Nat.zero_le _,it h⟩
  | pos i a t ia it => exact ⟨h.1.2,it h.2.2⟩

private theorem outerBelow {n i : Nat} {a t : Term} (h : n<i) (ht : outerBound n t) :
    LT t (D i a) := by
  cases t with
  | zero => exact .zero
  | cons j b t => exact .index (Nat.lt_of_le_of_lt ht.1 h)

private theorem generators_split {f : X→Term} {n : Nat} (w : Word X) (h : Bounds n w) :
    ∀ q∈G 0 (expand f w), outerBound n q ∨ ∃ x∈Support w, q=f x ∨ q∈G 0 (f x) := by
  induction w with
  | zero => simp [expand,G]
  | atom x t it =>
    intro q hq
    simp only [expand,G,Nat.not_lt_zero,ite_false,List.mem_append,List.mem_cons] at hq
    rcases hq with (hq|hq)|hq
    · exact Or.inr ⟨x,by simp [Support],Or.inl hq⟩
    · exact Or.inr ⟨x,by simp [Support],Or.inr hq⟩
    · rcases it h q hq with e|⟨y,hy,e⟩
      · exact Or.inl e
      · exact Or.inr ⟨y,by simp [Support,hy],e⟩
  | pos i a t ia it =>
    intro q hq
    simp only [expand,G,Nat.not_lt_zero,ite_false,List.mem_append,List.mem_cons] at hq
    rcases hq with (rfl|hq)|hq
    · exact Or.inl (outer_expand _ _ _ h.2.1)
    · rcases ia h.2.1 q hq with e|⟨x,hx,e⟩
      · exact Or.inl e
      · exact Or.inr ⟨x,by simp [Support,hx],e⟩
    · rcases it h.2.2 q hq with e|⟨x,hx,e⟩
      · exact Or.inl e
      · exact Or.inr ⟨x,by simp [Support,hx],e⟩

private theorem atom_generator (f : X→Term) (w : Word X) (x : X)
    (h : x∈Support w) : f x∈G 0 (expand f w) := by
  induction w with
  | zero => simp [Support] at h
  | atom y t it =>
    simp only [Support,List.mem_cons] at h
    rcases h with rfl|h
    · simp [expand,G]
    · simp [expand,G,it h]
  | pos i a t ia it =>
    simp only [Support,List.mem_append] at h
    rcases h with h|h
    · simp [expand,G,ia h]
    · simp [expand,G,it h]

def arg (l : Label argLT) : Term :=
  match l.data with
  | some w => expand Subtype.val w
  | none => .zero

def major (l : Label argLT) : Term := D l.tag (arg l)
def lambda (l : Label argLT) : Term := maxWord (G 0 (major l))
def pad (l : Label argLT) : Term := appendPrincipal l.tag (arg l) (lambda l)

private theorem tag_large (l : Label argLT) : l.n<l.tag := by
  unfold Label.tag
  split <;> omega

private theorem arg_outer (l : Label argLT) : outerBound l.n (arg l) := by
  unfold arg
  split
  · rename_i w hw
    exact outer_expand _ _ _ (bounds_of_legal _ (l.valid w hw))
  · trivial

theorem major_legal (l : Label argLT) : Buchholz.Legal (major l) := by
  have ha : Buchholz.Legal (arg l) := by
    unfold arg
    split
    · rename_i w hw
      exact expand_legal (fun _ _ h=>h) (fun x=>x.property) w (l.valid w hw)
    · trivial
  refine ⟨ha,trivial,?_,trivial⟩
  have hg : G l.tag (arg l)=[] := by
    unfold arg
    split
    · rename_i w hw
      rw [gen_expand (Nat.lt_of_le_of_lt (Nat.zero_le _) (tag_large l)),gen_empty (tag_large l) _ (bounds_of_legal _ (l.valid w hw))]
      rfl
    · rfl
  simp [O,hg]

theorem lambda_lt_pad (l : Label argLT) : LT (lambda l) (pad l) :=
  appendPrincipal_gt _ _ _

private theorem gen_lam (l : Label argLT) : ∀ q∈G 0 (lambda l), q∈G 0 (major l) := by
  intro q hq
  rcases maxWord_mem (G 0 (major l)) with h|h
  · change lambda l=.zero at h
    rw [h] at hq; simp [G] at hq
  · exact G_zero_nested _ h hq

theorem pad_legal (l : Label argLT) : Buchholz.Legal (D 0 (pad l)) := by
  have hmajor := major_legal l
  have hlam : Buchholz.Legal (lambda l) :=
    maxWord_legal _ (G_legal _ _ hmajor)
  refine ⟨appendPrincipal_legal _ _ _ hmajor hlam,trivial,?_,trivial⟩
  intro q hq
  have hq' : q∈G 0 (major l) := by
    rcases appendPrincipal_generators 0 l.tag (arg l) (lambda l) q hq with h|h
    · exact gen_lam l q h
    · exact h
  rcases maxWord_bounds _ q hq' with h|h
  · rw [h]
    exact lambda_lt_pad l
  · exact trans h (lambda_lt_pad l)

private theorem support_gen (l : Label argLT) (x : PrincipalArg) (h : x∈l.support) :
    x.val∈G 0 (major l) := by
  unfold Label.support at h
  unfold major
  simp only [D,G,Nat.not_lt_zero,ite_false,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  right
  unfold arg
  split at h
  · rename_i w hw
    simp [hw]
    exact atom_generator _ _ _ h
  · simp at h

theorem support_pad (l : Label argLT) (x : PrincipalArg) (h : x∈l.support) :
    LT x.val (pad l) := by
  rcases maxWord_bounds _ _ (support_gen l x h) with h|h
  · rw [h]
    exact lambda_lt_pad l
  · exact trans h (lambda_lt_pad l)

private theorem major_cmp {l m : Label argLT} (h : l.before m) : LT (major l) (major m) := by
  rcases h with h|⟨hn,a,b,ha,hb,hc⟩
  · exact .index h
  · have eq : l.tag=m.tag := by simp [Label.tag,ha,hb,hn]
    rw [major,major,eq]
    apply LT.arg
    simp [arg,ha,hb]
    exact expand_before (n:=m.n) (fun _ _ h=>h) hc
      (hn ▸ bounds_of_legal _ (l.valid a ha)) (bounds_of_legal _ (m.valid b hb))

private theorem zero_lt_of_lt {a b : Term} (h : LT a b) : LT .zero b := by
  cases h <;> exact .zero

private theorem major_le_pad (l : Label argLT) : major l=pad l ∨ LT (major l) (pad l) := by
  have hmem := (appendPrincipal_letters l.tag (arg l) (lambda l)).1
  have hlegal := (pad_legal l).1
  rcases trichotomy (major l) (pad l) with h|h|h
  · exact Or.inr h
  · exact Or.inl h
  · have hp := letter_below_single hlegal h hmem
    exact False.elim ((irrefl _) (D_lt_iff.mpr hp))

private theorem genMajorSplit (l : Label argLT) :
    ∀ q∈G 0 (major l), outerBound l.n q ∨ ∃ x∈l.support, q=x.val ∨ q∈G 0 x.val := by
  intro q hq
  simp only [major,D,G,Nat.not_lt_zero,ite_false,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|hq
  · exact Or.inl (arg_outer l)
  · unfold arg at hq
    split at hq
    · rename_i w hw
      have h := generators_split (f:=Subtype.val) w (bounds_of_legal _ (l.valid w hw)) q hq
      simpa [Label.support,hw] using h
    · simp [G] at hq

theorem pad_cmp {l m : Label argLT} (h : l.before m)
    (hs : ∀ x∈l.support, LT x.val (pad m)) : LT (pad l) (pad m) := by
  have hc := D_lt_iff.mp (major_cmp h)
  have hn : l.n≤m.n := by
    rcases h with h|h
    · unfold Label.tag at h
      split at h <;> split at h <;> omega
    · exact Nat.le_of_eq h.1
  have every : ∀ q∈G 0 (major l), LT q (pad m) := by
    intro q hq
    rcases genMajorSplit l q hq with hq|⟨x,hx,hq⟩
    · have hlt : LT q (major m) := outerBelow (Nat.lt_of_le_of_lt hn (tag_large m)) hq
      rcases major_le_pad m with e|e
      · rwa [e] at hlt
      · exact trans hlt e
    · rcases hq with rfl|hq
      · exact hs x hx
      · exact trans (x.property.2.2.1 q hq) (hs x hx)
  have lam : LT (lambda l) (pad m) := by
    rcases maxWord_mem (G 0 (major l)) with h|h
    · change lambda l=.zero at h
      rw [h]
      exact zero_lt_of_lt (lambda_lt_pad m)
    · exact every _ h
  exact appendPrincipal_below hc lam (appendPrincipal_lower_letters _ _ _)

/-- A concrete collapse of the paper's unbounded U operator into the
ordinary legal index-zero principals, using its actual generator padding. -/
def upperCollapse : Collapse argLT where
  theta l := ⟨pad l,pad_legal l⟩
  support_lt := support_pad
  compare_lt := fun _ _ h hs => pad_cmp h hs

#print axioms pad_legal
#print axioms support_pad
#print axioms pad_cmp
#print axioms upperCollapse
end ParameterFreeReaders.Buchholz.Relative
