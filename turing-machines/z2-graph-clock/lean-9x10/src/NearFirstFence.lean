import NearCapOneTermination

namespace NearFirstFence
open Z2LexicalBM4Shadow NearCapOneTermination
open Z2LexicalBM4ShadowTotal (expand_width_of_pivot length_trim parent_spec topAt_parent)

theorem canNotSkipTwo {a : Matrix} (above : 2 < a.length) :
    2 ≤ (expand a 1).length := by
  cases atTop : topAt a (a.length-1) with
  | none =>
    simp only [expand, atTop, length_trim, List.length_take,
      Nat.min_eq_left (show a.length-1 ≤ a.length by omega)]
    omega
  | some p =>
    have lt := (parent_spec (topAt_parent atTop)).1
    rw [expand_width_of_pivot atTop]
    omega

/-- The event is eligible at width two, never at width zero or one.
    Only a width strictly above two may take a counted cap-one move. -/
inductive FirstFence : Matrix → Nat → Matrix → Prop
  | hit {a} (width : a.length = 2) : FirstFence a 0 a
  | move {a n b} (above : 2 < a.length) (tail : FirstFence (expand a 1) n b) :
      FirstFence a (n+1) b

theorem witness {a : Matrix} {n : Nat} (bound : 2 ≤ a.length)
    (finish : (walk n a).length ≤ 2) : ∃ k b, FirstFence a k b := by
  induction n generalizing a with
  | zero => exact ⟨0,a,.hit (by simpa [walk] using Nat.le_antisymm finish bound)⟩
  | succ n ih =>
    by_cases eq : a.length = 2
    · exact ⟨0,a,.hit eq⟩
    · have above : 2 < a.length := by omega
      obtain ⟨k,b,t⟩ := ih (canNotSkipTwo above) (by simpa [walk] using finish)
      exact ⟨k+1,b,.move above t⟩

theorem exact {a : Matrix} {n : Nat} {b : Matrix} (t : FirstFence a n b) :
    walk n a = b ∧ b.length = 2 ∧ ∀ i < n, 2 < (walk i a).length := by
  induction t with
  | hit width => exact ⟨rfl,width,by omega⟩
  | @move a n b above tail ih =>
    refine ⟨ih.1,ih.2.1,?_⟩
    intro i lt
    cases i with
    | zero => exact above
    | succ i => exact ih.2.2 i (by omega)

theorem unique {a : Matrix} {n m : Nat} {b c : Matrix}
    (t : FirstFence a n b) (u : FirstFence a m c) : n=m ∧ b=c := by
  have h := exact t
  have g := exact u
  have e : n=m := by
    rcases Nat.lt_trichotomy n m with l | e | r
    · have bad := g.2.2 n l
      rw [h.1,h.2.1] at bad
      omega
    · exact e
    · have bad := h.2.2 m r
      rw [g.1,g.2.1] at bad
      omega
  exact ⟨e,h.1.symm.trans (e ▸ g.1)⟩

theorem nearStage (h : Nat) :
    ∃ n b, FirstFence (NearGeneratedRoute.near (h+2)) n b ∧ 0<n := by
  have f := NearCapOneTermination.allNear h
  obtain ⟨n,f⟩ := f
  obtain ⟨k,b,t⟩ := witness (show 2 ≤ (NearGeneratedRoute.near (h+2)).length by simp [NearGeneratedRoute.near]) f
  refine ⟨k,b,t,?_⟩
  cases t with
  | hit bad => simp [NearGeneratedRoute.near] at bad
  | move _ _ => omega

/-- Finite source completion trace for the first k cofinal heights.  Each
    witness lists one stage length, in order and with no skipped height. -/
inductive Epochs : Nat → List Nat → Prop
  | empty (h : Nat) : Epochs h []
  | next {h n ns b} (stage : FirstFence (NearGeneratedRoute.near (h+2)) n b)
      (rest : Epochs (h+1) ns) : Epochs h (n::ns)

theorem prefixes (k h : Nat) : ∃ ns, ns.length=k ∧ Epochs h ns := by
  induction k generalizing h with
  | zero => exact ⟨[],rfl,.empty h⟩
  | succ k ih =>
    obtain ⟨n,b,stage,_⟩ := nearStage h
    obtain ⟨ns,size,rest⟩ := ih (h+1)
    exact ⟨n::ns,by simp [size],.next stage rest⟩

/-- Warm numerical register. A width-two completion emits exactly PRE0 and
    installs the next height. Widths below two are silent stuck input,
    not a substitute for completing an admitted stage. -/
structure Clock where
  stage : Nat
  matrix : Matrix

def start (h : Nat) : Clock := ⟨h,NearGeneratedRoute.near (h+2)⟩

def clockStep (c : Clock) : Clock × List Nat :=
  if 2 < c.matrix.length then (⟨c.stage,expand c.matrix 1⟩,[])
  else if c.matrix.length = 2 then (start (c.stage+1),[0])
  else (c,[])

def segment : Nat → Clock → Clock × List Nat
  | 0,c => (c,[])
  | n+1,c => let a := clockStep c
               let b := segment n a.1
               (b.1,a.2 ++ b.2)

theorem segmentAdd (a b : Nat) (c : Clock) :
    segment (a+b) c =
      ((segment b (segment a c).1).1,(segment a c).2 ++ (segment b (segment a c).1).2) := by
  induction a generalizing c with
  | zero => simp [segment]
  | succ a ih => rw [Nat.succ_add]; simp [segment,ih,List.append_assoc]

theorem registered {a b : Matrix} {n : Nat} (f : FirstFence a n b) (h : Nat) :
    segment (n+1) ⟨h,a⟩ = (start (h+1),[0]) := by
  induction f with
  | hit w => simp [segment,clockStep,w]
  | move above rest ih =>
    rw [segment]
    simp only [clockStep, if_pos above, List.nil_append]
    rw [ih]

/-- Every kth output exists in one and the same deterministic warm clock.
    The finite cold prefix is outside this theorem. -/
theorem clockRecurrence (k h : Nat) :
    ∃ ticks, segment ticks (start h) = (start (h+k),List.replicate k 0) := by
  induction k generalizing h with
  | zero => exact ⟨0,by simp [segment]⟩
  | succ k ih =>
    obtain ⟨n,b,f,_⟩ := nearStage h
    obtain ⟨rest,tail⟩ := ih (h+1)
    refine ⟨(n+1)+rest,?_⟩
    rw [segmentAdd,show segment (n+1) (start h) = (start (h+1),[0]) from registered f h]
    rw [tail]
    simp only [List.singleton_append,Prod.mk.injEq]
    constructor
    · congr 1
      omega
    · exact List.replicate_succ.symm

#print axioms clockRecurrence
#print axioms canNotSkipTwo
#print axioms nearStage
#print axioms prefixes
end NearFirstFence
