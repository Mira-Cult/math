import GuardedSequent.Core.Phase
import ArithmeticCalculus.Embedding
/-! Tagged values. A valuation is total even for unused sorts: the
well-sortedness obligation is imposed exactly on admitted levels. -/
namespace RichGentzen
open Z3Source
abbrev S := SortTy

structure Domain (k : Nat) (s : S) where
  carrier : Type
  name : carrier → E
  sorted : ∀ x, s.level < k → OK k [] (name x) (.obj s.level)

structure Number (k : Nat) where
  name : E
  sorted : 0 < k → Gnd k name

structure Predicate {k : Nat} {s : S} (D : Domain k s) where
  name : E
  sorted : s.level+1 < k → OK k [] name (.obj (s.level+1))
  run : D.carrier → Fact k
  laws : ∀ v, Bracket (.ap name (D.name v)) (run v)

def domain (k : Nat) : (s : S) → Domain k s
  | .nat => ⟨Number k,Number.name,Number.sorted⟩
  | .set s =>
    let D := domain k s
    ⟨Predicate D,Predicate.name,Predicate.sorted⟩

abbrev V (k : Nat) (s : S) := (domain k s).carrier
def tag {k : Nat} {s : S} (v : V k s) : E := (domain k s).name v
def action {k : Nat} {s : S} (w : V k (.set s)) (v : V k s) : Fact k :=
  Predicate.run (D := domain k s) w v
theorem action_law {k : Nat} {s : S} (w : V k (.set s)) (v : V k s) :
    Bracket (.ap (tag w) (tag v)) (action w v) :=
  Predicate.laws (D := domain k s) w v

def fresh (k : Nat) : (s : S) → Nat → V k s
  | .nat, i => (⟨.p 0 i,fun h => .p h⟩ : Number k)
  | .set s, i => (⟨.p (s.level+1) i, fun h => .p h,
    fun v => Fact.atom k (.ap (.p (s.level+1) i) (tag v)),
    fun _ => Bracket.ap _ _ _⟩ : Predicate (domain k s))

theorem fresh_tag (k : Nat) (s : S) (i : Nat) : tag (fresh k s i) = .p s.level i := by
  cases s <;> rfl

variable {k : Nat} {s : S}

theorem tag_ok (v : V k s) (h : s.level < k) : OK k [] (tag v) (.obj s.level) :=
  (domain k s).sorted v h

def z (k : Nat) : V k .nat := (⟨.zero, fun h => .zero h⟩ : Number k)
def su (x : V k .nat) : V k .nat :=
  (⟨.succ (tag x), fun h => .succ (tag_ok x h)⟩ : Number k)
def plus (x y : V k .nat) : V k .nat :=
  (⟨.add (tag x) (tag y), fun h => .add (tag_ok x h) (tag_ok y h)⟩ : Number k)
def times (x y : V k .nat) : V k .nat :=
  (⟨.mul (tag x) (tag y), fun h => .mul (tag_ok x h) (tag_ok y h)⟩ : Number k)

def numeralE (x y : V k .nat) : Fact k := Fact.atom k (.eq (tag x) (tag y))

def abstractV {t : E} (ok : OK k [s.level] t .fm) (P : V k s → Fact k)
    (h : ∀ v, Bracket (E.plug (tag v) 0 t) (P v)) : V k (.set s) :=
  (⟨.abs s.level t, fun b => .abs b ok,P,fun v => (h v).beta⟩ : Predicate (domain k s))

/-- A value whose actions are definitionally supplied by the specified
family. This package carries syntax, not a comprehension assumption. -/
def Offered (s : S) (P : V k s → Fact k) :=
  ∃ t, OK k [s.level] t .fm ∧ ∀ v, Bracket (E.plug (tag v) 0 t) (P v)

theorem Offered.witness {P : V k s → Fact k} (h : Offered s P) :
    ∃ w : V k (.set s), ∀ v, action w v = P v := by
  obtain ⟨_,ok,b⟩ := h
  exact ⟨abstractV ok P b, fun _ => rfl⟩
end RichGentzen
