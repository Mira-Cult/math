import Init

/-!
**Search terms** · higher-order budget | source-issued sponsorship | application
potential | polymorphic credit | finite copy reserve

A language of finite open cost expressions. Variables range over reusable values.
Only *closed bills* can be spent. Filling a template never applies a function.
This module has no proof syntax, transition system or termination hypothesis.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor

mutual
inductive Arg where
  | slot (i : Nat)
  | unit
  | pair (l r : Arg)
  | fn (body : Plan)
  | one (body : Plan) (x : Arg)
  | two (body : Plan) (x y : Arg)
inductive Plan where
  | stop
  | reserve (p : Plan)
  | both (right : Bool) (p q : Plan)
  | use (f x : Arg)
  | push (x : Arg) (p : Plan)
  | route (slots : List Nat) (p : Plan)
  | split (p : Plan)
end

inductive V where
  | unit
  | pair (l r : V)
  | fn (body : Plan) (capture : List V)

abbrev Store := List V
def get (g : Store) (i : Nat) : V := g[i]?.getD .unit

def Arg.fill (g : Store) : Arg → V
  | .slot i => get g i
  | .unit => .unit
  | .pair l r => .pair (l.fill g) (r.fill g)
  | .fn b => .fn b g
  | .one b x => .fn b [x.fill g]
  | .two b x y => .fn b [x.fill g,y.fill g]

inductive Bill where
  | zero
  | cap (sub : Bill)
  | both (right : Bool) (l r : Bill)
  | apply (f x : V)

/-- Simultaneous substitution for data slots. No call is unfolded, even
if its operand and receiver both come from the same slot. -/
def Plan.fill (g : Store) : Plan → Bill
  | .stop => .zero
  | .reserve p => .cap (p.fill g)
  | .both r p q => .both r (p.fill g) (q.fill g)
  | .use f x => .apply (f.fill g) (x.fill g)
  | .push x p => p.fill (x.fill g :: g)
  | .route is p => p.fill (is.map (get g))
  | .split p =>
    match g with
    | .pair x y :: t => p.fill (x :: y :: t)
    | _ => .zero

/-- This check does not evaluate a nested application. One sponsor is
removed. Both sides are reserved, and the selector controls erasure only. -/
def Bill.next? : Bill → Option Bill
  | .zero => none
  | .cap p => some p
  | .both b x y => some (if b then y else x)
  | .apply (.fn p g) x => some (p.fill (x :: g))
  | .apply _ _ => none

/-- Independent of any branch selector. The multiset rule also allows
issuing arbitrarily many copies *below* one removed sponsor. -/
inductive Child : Bill → Bill → Prop where
  | cap (p : Bill) : Child p (.cap p)
  | left (r : Bool) (p q : Bill) : Child p (.both r p q)
  | right (r : Bool) (p q : Bill) : Child q (.both r p q)
  | apply (p : Plan) (g : Store) (x : V) : Child (p.fill (x::g)) (.apply (.fn p g) x)

theorem selectedChild {x y : Bill} (h : x.next? = some y) : Child y x := by
  cases x with
  | zero => contradiction
  | cap p => cases h; exact .cap _
  | both r p q =>
    cases r
    · cases h; exact .left ..
    · cases h; exact .right ..
  | apply f x =>
    cases f <;> try contradiction
    cases h
    exact .apply ..

/-- A ground interpretation can distinguish an ordinary reserve from
a functional application. It may use natural sums, unary towers, etc.
No equations, recursive evaluator or well-order proof are required of it. -/
structure Scale (A : Type) where
  zero : A
  cap : A → A
  both : A → A → A
  app : A → A

inductive At {A : Type} (s : Scale A) : Bill → A → Prop where
  | zero : At s .zero s.zero
  | cap {p : Bill} {x : A} : At s p x → At s (.cap p) (s.cap x)
  | both {p q : Bill} {x y : A} (r : Bool) :
      At s p x → At s q y → At s (.both r p q) (s.both x y)
  | apply {p : Plan} {g : Store} {x : V} {y : A} :
      At s (p.fill (x::g)) y → At s (.apply (.fn p g) x) (s.app y)

def Funded (b : Bill) : Prop := ∀ ⦃A : Type⦄ (s : Scale A), ∃ a, At s b a

theorem Funded.zero : Funded .zero := by intro A s; exact ⟨s.zero,.zero⟩

theorem Funded.cap {p : Bill} (h : Funded p) : Funded (.cap p) := by
  intro A s
  obtain ⟨_,v⟩ := h s
  exact ⟨_,.cap v⟩

theorem Funded.both {p q : Bill} (r : Bool) (h : Funded p) (j : Funded q) :
    Funded (.both r p q) := by
  intro A s
  obtain ⟨_,v⟩ := h s
  obtain ⟨_,w⟩ := j s
  exact ⟨_,.both r v w⟩

theorem Funded.fn {p : Plan} {g : Store} {x : V} (h : Funded (p.fill (x::g))) :
    Funded (.apply (.fn p g) x) := by
  intro A s
  obtain ⟨_,v⟩ := h s
  exact ⟨_,.apply v⟩

theorem Child.inherit {p q : Bill} (e : Child p q) (f : Funded q) : Funded p := by
  intro A s
  obtain ⟨a,h⟩ := f s
  cases e <;> cases h <;> exact ⟨_,by assumption⟩

theorem At.unique {A : Type} {s : Scale A} {p : Bill} {x y : A} (h : At s p x)
    (j : At s p y) : x = y := by
  induction h generalizing y with
  | zero => cases j; rfl
  | cap _ ih => cases j; exact congrArg _ (ih (by assumption))
  | both _ _ _ ih jh => cases j with | both _ p q => rw [ih p,jh q]
  | apply _ ih => cases j; exact congrArg _ (ih (by assumption))

structure Strict {A : Type} (s : Scale A) (lt : A → A → Prop) : Prop where
  cap : ∀ a, lt a (s.cap a)
  left : ∀ a b, lt a (s.both a b)
  right : ∀ a b, lt b (s.both a b)
  app : ∀ a, lt a (s.app a)

theorem Child.strict {A : Type} {s : Scale A} {lt : A → A → Prop}
    (w : Strict s lt) {p q : Bill} (e : Child p q) {y : A} (h : At s q y) :
    ∃ x, At s p x ∧ lt x y := by
  cases e with
  | cap => cases h; exact ⟨_,by assumption,w.cap _⟩
  | left => cases h; exact ⟨_,by assumption,w.left _ _⟩
  | right => cases h; exact ⟨_,by assumption,w.right _ _⟩
  | apply => cases h; exact ⟨_,by assumption,w.app _⟩

/-- A semantic separating scale. Neither a launch term nor a debit
contains its value at this scale. -/
def level : Scale Nat := ⟨0,Nat.succ,fun x y => x+y+1,Nat.succ⟩

theorem level_strict : Strict level Nat.lt := by
  constructor <;> simp [level] <;> intros <;> omega

abbrev Ticket := {p : Bill // Funded p}
def Earlier (x y : Ticket) := Child x.val y.val

theorem earlier_wf : WellFounded Earlier := by
  constructor
  intro p
  obtain ⟨n,h⟩ := p.property level
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    constructor
    intro q e
    obtain ⟨m,u,sm⟩ := Child.strict level_strict e h
    exact ih m sm q u

/-- An online, witnessed comparison. The selected reductions are
deterministic even though the order funds both arms simultaneously. -/
inductive Spends : Nat → Bill → Bill → Prop where
  | nil (p : Bill) : Spends 0 p p
  | step {p q u : Bill} {n : Nat} : p.next? = some q → Spends n q u → Spends (n+1) p u

theorem Spends.one {p q : Bill} (e : p.next? = some q) : Spends 1 p q :=
  .step e (.nil _)

theorem Spends.trans {p q r : Bill} {n m : Nat} (h : Spends n p q) (j : Spends m q r) :
    Spends (n+m) p r := by
  induction h with
  | nil => simpa using j
  | step e _ ih => rw [Nat.succ_add]; exact .step e (ih j)

theorem Spends.funded {p q : Bill} {n : Nat} (h : Spends n p q) (f : Funded p) :
    Funded q := by
  induction h with
  | nil => exact f
  | step e _ ih => exact ih ((selectedChild e).inherit f)

theorem Spends.strict {p q : Bill} {n : Nat} (h : Spends n p q) {a : Nat} (atP : At level p a) :
    ∃ b, At level q b ∧ b+n ≤ a := by
  induction h generalizing a with
  | nil => exact ⟨_,atP,Nat.le_refl _⟩
  | step e _ ih =>
    obtain ⟨c,t,small⟩ := (selectedChild e).strict level_strict atP
    obtain ⟨b,l,w⟩ := ih t
    change c < a at small
    exact ⟨b,l,by omega⟩

def withdraw : Nat → Bill → Option Bill
  | 0,p => some p
  | n+1,p => p.next?.bind (withdraw n)

theorem withdraw_iff {n : Nat} {p q : Bill} : withdraw n p = some q ↔ Spends n p q := by
  induction n generalizing p with
  | zero => constructor <;> intro h <;> cases h <;> constructor
  | succ n ih =>
    rw [withdraw,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨u,e,r⟩
      exact .step e (ih.mp r)
    · intro h
      cases h with
      | step e r => exact ⟨_,e,ih.mpr r⟩

#print axioms earlier_wf
#print axioms Spends.strict
#print axioms withdraw_iff

end StockSponsor
