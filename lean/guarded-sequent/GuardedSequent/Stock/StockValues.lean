import GuardedSequent.Stock.StockPhase
/-! Quantified values are just sorted syntactic objects. A comprehension
witness is attached to its body by two explicit transports, not by a
semantic choice of an arbitrary set. -/
namespace RichGentzen.Stock
open Z3Source
variable {k : Nat} {s : S} {C : Br}

structure V (k : Nat) (s : S) where
  name : E
  sorted : s.level < k → OK k [] name (.obj s.level)

def tag (v : V k s) := v.name
def action (w : V k (.set s)) (v : V k s) : Fact k :=
  Fact.atom k (.ap (tag w) (tag v))

def action_law (w : V k (.set s)) (v : V k s) :
    Bracket (.ap (tag w) (tag v)) (action w v) := Bracket.ap k _ _

def fresh (k : Nat) (s : S) (i : Nat) : V k s := ⟨.p s.level i,fun h => .p h⟩
theorem fresh_tag (k : Nat) (s : S) (i : Nat) : tag (fresh k s i) = .p s.level i := rfl

theorem tag_ok (v : V k s) (h : s.level < k) : OK k [] (tag v) (.obj s.level) :=
  v.sorted h

def z (k : Nat) : V k .nat := ⟨.zero, fun h => .zero h⟩
def su (x : V k .nat) : V k .nat := ⟨.succ (tag x), fun h => .succ (tag_ok x h)⟩
def plus (x y : V k .nat) : V k .nat :=
  ⟨.add (tag x) (tag y), fun h => .add (tag_ok x h) (tag_ok y h)⟩
def times (x y : V k .nat) : V k .nat :=
  ⟨.mul (tag x) (tag y), fun h => .mul (tag_ok x h) (tag_ok y h)⟩

def numeralE (x y : V k .nat) : Fact k := Fact.equation k (tag x) (tag y)

structure Offered (s : S) (P : V k s → Fact k) where
  body : E
  wf : OK k [s.level] body .fm
  bracket : ∀ v, Bracket (E.plug (tag v) 0 body) (P v)

variable {P : V k s → Fact k}

def Offered.witness (o : Offered s P) : V k (.set s) :=
  ⟨.abs s.level o.body,fun g => .abs g o.wf⟩

theorem Offered.ok (o : Offered s P) (g : s.level+1 < k) (v : V k s) :
    OK k [] (.ap (tag o.witness) (tag v)) .fm :=
  .ap (s:=s.level) (o.witness.sorted g) (v.sorted (by omega))

def Offered.into (o : Offered s P) (g : s.level+1 < k) (v : V k s)
    (x : P v C) : action o.witness v C :=
  Bracket.convert (o.ok g v) (o.bracket v).beta (action_law _ _) x

def Offered.out (o : Offered s P) (g : s.level+1 < k) (v : V k s)
    (x : action o.witness v C) : P v C :=
  Bracket.convert (o.ok g v) (action_law _ _) (o.bracket v).beta x

end RichGentzen.Stock
