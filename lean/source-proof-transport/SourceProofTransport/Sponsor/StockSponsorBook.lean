import ResourceAccounting.Sponsor.Calculus

/-!
**Search terms** · multiset ordinal | parent sponsorship | paid reentry |
finite subordinate issuance | advance reserve | immutable alias

Replacing a single active ticket by any finite list of proper children.
The generic rule permits a reply to choose an unbounded multiplicity.
The whole replacement, including every copy, is subordinate to that parent.
-/

set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor

abbrev Book := List Ticket

/-- A step must consume one live occurrence. The same immutable body may
be captured more than once without producing any tickets. -/
inductive Replace : Book → Book → Prop where
  | issue {x : Ticket} {xs : Book} (rest : Book) :
      (∀ y ∈ xs, Earlier y x) → Replace (xs ++ rest) (x :: rest)
  | keep {l r : Book} (x : Ticket) : Replace l r → Replace (x :: l) (x :: r)

theorem Replace.split {l r w : Book} (e : Replace w (l++r)) :
    (∃ z, w = z ++ r ∧ Replace z l) ∨ (∃ z, w = l ++ z ∧ Replace z r) := by
  induction l generalizing w with
  | nil => exact .inr ⟨_,rfl,e⟩
  | cons a l ih =>
    cases e with
    | @issue _ xs _ small =>
      exact .inl ⟨xs++l,(List.append_assoc xs l r).symm,.issue _ small⟩
    | keep _ step =>
      rcases ih step with ⟨z,rfl,sub⟩|⟨z,rfl,sub⟩
      · exact .inl ⟨a::z,rfl,.keep _ sub⟩
      · exact .inr ⟨z,rfl,sub⟩

theorem accessible_append {p q : Book} (a : Acc Replace p) (b : Acc Replace q) :
    Acc Replace (p++q) := by
  induction a generalizing q with
  | intro p _ ih =>
    induction b with
    | intro q prior jh =>
      constructor
      intro u e
      rcases e.split with ⟨z,rfl,sub⟩|⟨z,rfl,sub⟩
      · exact ih z sub (.intro _ prior)
      · exact jh z sub

theorem accessible_book (l : Book) (h : ∀ x ∈ l, Acc Replace [x]) : Acc Replace l := by
  induction l with
  | nil => exact .intro _ (by intro y step; cases step)
  | cons x l ih =>
    exact accessible_append (h _ List.mem_cons_self)
      (ih (fun z m => h _ (List.mem_cons_of_mem _ m)))

theorem single_ticket (x : Ticket) : Acc Replace [x] := by
  induction x using earlier_wf.induction with
  | h x ih =>
    constructor
    intro w e
    cases e with
    | @issue _ xs _ small =>
      rw [List.append_nil]
      exact accessible_book _ (fun z m => ih _ (small z m))
    | keep _ e => cases e

theorem replacement_wf : WellFounded Replace :=
  ⟨fun l => accessible_book l (fun x _ => single_ticket x)⟩

/-- Even unboundedly many separately spendable copies under one
pre-existing offer require one strictly larger live occurrence. -/
theorem finite_copies {x y : Ticket} (sub : Earlier y x) (m : Nat) (rest : Book) :
    Replace (List.replicate m y ++ rest) (x :: rest) := by
  apply Replace.issue
  intro z mem
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
  exact sub

theorem no_unpaid_copy (x : Ticket) (xs : Book) : ¬ Replace (x::x::xs) (x::xs) := by
  intro h
  have tail : Replace (x::xs) (x::x::xs) := by
    simpa using Replace.issue (x:=x) (xs:=[]) (x::xs) (by simp)
  have cycle (a b : Book) : Replace a b → Replace b a → False := by
    induction a using replacement_wf.induction generalizing b with
    | h a ih =>
      intro e f
      exact ih _ f _ f e
  exact cycle _ _ h tail

#print axioms replacement_wf
#print axioms finite_copies
#print axioms no_unpaid_copy
end StockSponsor
