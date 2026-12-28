import ResourceAccounting.Sponsor.Serial

/-!
**Search terms** · agenda clock | deterministic multiset withdrawal |
no free live alias | exact sibling tail | dual branch issuance |
static start | lexicographic administrative debt

One execution of a pair must service *both* components in order.
The clock knows nothing of proof terms, labels or logical success.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live
abbrev Queue := List Bill

def pop : Queue → Option Queue
  | [] => none
  | .zero::s => some s
  | .both _ p q::s => some (p::q::s)
  | p::s => (single p).map (· :: s)

inductive Moves : Nat → Queue → Queue → Prop where
  | nil (p : Queue) : Moves 0 p p
  | step {p q r : Queue} {n : Nat} : pop p = some q → Moves n q r → Moves (n+1) p r

variable {p q r : Queue} {b c : Bill} {i j : Nat}

theorem Moves.one (e : pop p = some q) : Moves 1 p q := .step e (.nil _)

theorem Moves.trans (e : Moves i p q) (f : Moves j q r) : Moves (i+j) p r := by
  induction e with
  | nil => simpa using f
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih f)

theorem Serial.keep (e : Serial i b c) (s : Queue) : Moves i (b::s) (c::s) := by
  induction e with
  | nil => exact .nil _
  | @step b d _ _ h _ ih =>
    refine .step ?_ ih
    cases b with
    | zero | both => contradiction
    | cap | apply => exact congrArg (Option.map (· :: s)) h

theorem pop_split (t : Bool) (b c : Bill) (s : Queue) :
    pop (.both t b c :: s) = some (b :: c :: s) := rfl

/-- A counting interpretation for the well-foundedness proof only.
No transition and no launch function is given an interpretation. -/
def serialScale : Scale Nat := ⟨1,Nat.succ,fun x y => x+y+1,Nat.succ⟩

inductive Total : Queue → Nat → Prop where
  | nil : Total [] 0
  | cons {b : Bill} {q : Queue} {i j : Nat} :
      At serialScale b i → Total q j → Total (b::q) (i+j)

theorem Total.pop (w : Total p i) (e : Live.pop p = some q) :
    ∃ j, Total q j ∧ i = j+1 := by
  cases w with
  | nil => contradiction
  | cons x tail =>
    cases x with
    | zero =>
      cases e
      exact ⟨_,tail,Nat.add_comm _ _⟩
    | cap x =>
      cases e
      exact ⟨_,.cons x tail,Nat.succ_add _ _⟩
    | apply x =>
      cases e
      exact ⟨_,.cons x tail,Nat.succ_add _ _⟩
    | both _ x y =>
      cases e
      exact ⟨_,.cons x (.cons y tail),by simp only [serialScale]; omega⟩

theorem Total.moves (w : Total p i) (e : Moves j p q) :
    ∃ n, Total q n ∧ i = n+j := by
  induction e generalizing i with
  | nil => exact ⟨_,w,rfl⟩
  | step h _ ih =>
    obtain ⟨_,u,eq⟩ := w.pop h
    obtain ⟨_,v,eq'⟩ := ih u
    exact ⟨_,v,by omega⟩

def Backed (p : Queue) := ∀ b ∈ p, Funded b

theorem Backed.total (f : Backed p) : ∃ n, Total p n := by
  induction p with
  | nil => exact ⟨_,.nil⟩
  | cons b s ih =>
    obtain ⟨_,v⟩ := f b List.mem_cons_self serialScale
    obtain ⟨_,w⟩ := ih (fun _ mem => f _ (List.mem_cons_of_mem _ mem))
    exact ⟨_,.cons v w⟩

theorem Backed.pop (f : Backed p) (e : Live.pop p = some q) : Backed q := by
  cases p with
  | nil => contradiction
  | cons b s =>
    have u := f b List.mem_cons_self
    have tail : Backed s := fun _ mem => f _ (List.mem_cons_of_mem _ mem)
    cases b with
    | zero => cases e; exact tail
    | both =>
      cases e
      intro c m
      rcases List.mem_cons.mp m with rfl|m
      · exact (Child.left ..).inherit u
      rcases List.mem_cons.mp m with rfl|m
      · exact (Child.right ..).inherit u
      exact tail _ m
    | cap =>
      cases e
      intro c m
      rcases List.mem_cons.mp m with rfl|m
      · exact (Child.cap ..).inherit u
      exact tail _ m
    | apply v x =>
      cases v <;> try contradiction
      cases e
      intro c m
      rcases List.mem_cons.mp m with rfl|m
      · exact (Child.apply ..).inherit u
      exact tail _ m

theorem Backed.moves (f : Backed p) (e : Moves j p q) : Backed q := by
  induction e with
  | nil => exact f
  | step h _ ih => exact ih (f.pop h)

structure Dial where
  queue : Queue
  debt : Nat

def Falls (y x : Dial) : Prop :=
  ∃ n, Moves n x.queue y.queue ∧ (n = 0 → y.debt < x.debt)

theorem Total.accessible (w : Total p i) (d : Nat) : Acc Falls ⟨p,d⟩ := by
  induction i using Nat.strongRecOn generalizing p d with
  | ind i ih =>
    induction d using Nat.strongRecOn with
    | ind d jh =>
      constructor
      rintro ⟨q,a⟩ ⟨n,h,lt⟩
      obtain ⟨m,v,eq⟩ := w.moves h
      cases n with
      | zero =>
        cases h
        exact jh a (lt rfl)
      | succ n => exact ih m (by omega) v a

theorem funded_wf (x : Dial) (ok : Backed x.queue) : Acc Falls x :=
  ok.total.elim (fun _ w => w.accessible x.debt)

/-- Even a duplicated immutable value cannot produce a second
live permission by a positive clock advance. -/
theorem no_copy (b : Bill) (s : Queue) (f : Backed (b::s)) (n : Nat) :
    ¬ Moves (n+1) (b::s) (b::b::s) := by
  intro e
  obtain ⟨_,w⟩ := f.total
  obtain ⟨_,v,eq⟩ := w.moves e
  cases v with
  | cons _ u =>
    have unique : ∀ {p a b}, Total p a → Total p b → a = b := by
      intro p a b x y
      induction x generalizing b with
      | nil => cases y; rfl
      | cons l _ ih =>
        cases y with
        | cons l' r' => rw [l.unique l',ih r']
    have := unique w u
    omega

#print axioms funded_wf
#print axioms no_copy

end StockSponsor.Live
