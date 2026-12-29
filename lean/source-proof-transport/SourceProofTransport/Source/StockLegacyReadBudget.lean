import SourceProofTransport.Source.StockLegacyReadArity

/-! Canonical source-side upper count for the historical legacy EqRefl
read grammar. This is an effective quote in the source sort; it does not
invoke prepare, solveOneRoot, material normalization, or inspect output. -/
namespace StockLegacyReadBudget
open Z3Source RichGentzen
open StockSealedRelation (Request)
open StockLegacyReadArity

structure Cost where
  tree : Nat
  line : Nat
  deriving Repr

def Cost.add (a b : Cost) : Cost := ⟨a.tree+b.tree,a.line+b.line⟩
def Cost.le (a b : Cost) : Prop := a.tree ≤ b.tree ∧ a.line ≤ b.line

def widen (x : Cost) : Cost := ⟨34+2*x.tree,2*x.line⟩
def finiteByRank : Nat → Cost
  | 0 => ⟨123,4⟩
  | j+1 => widen (finiteByRank j)

def tariff (k : Nat) : Nat :=
  let bill := finiteByRank k
  2+2*(bill.tree+bill.line)

def quote (r : Request) : Nat := tariff r.sort.level

/-- The interface expressed in constructor weights, with two independently
charged children. Semantic cut-free audit/provenance are other theorems. -/
inductive Envelope : Nat → Cost → Prop where
  | zero {v : Cost} : v.le ⟨123,4⟩ → Envelope 0 v
  | layer {rank : Nat} {p q c : Cost} :
    Envelope rank p → Envelope rank q → c.le ⟨34,0⟩ →
    Envelope (rank+1) (Cost.add c (Cost.add p q))

theorem envelope {rank : Nat} {bill : Cost} (h : Envelope rank bill) :
    bill.le (finiteByRank rank) := by
  induction h with
  | zero a => exact a
  | @layer rank p q c _ _ cost il ir =>
    simp only [Cost.le,Cost.add,finiteByRank,widen] at cost il ir ⊢
    exact ⟨by omega,by omega⟩

theorem exactScale (j : Nat) :
    (finiteByRank j).tree + 34 = 157 * 2^j ∧
    (finiteByRank j).line = 4 * 2^j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨t,l⟩ := ih
    change (34+2*(finiteByRank j).tree)+34 = 157*2^(j+1) ∧
      2*(finiteByRank j).line = 4*2^(j+1)
    rw [Nat.pow_succ]
    omega

theorem requestPlan {k : Nat} (k0 : 1 < k) {r : Request} (room : r.sort.level < k)
    (owner : StockLegacyReadClosure.Read k r) :
    Plan k r (units r.sort.level) ∧ units r.sort.level + 1 = 2^(r.sort.level+1) :=
  ⟨full k k0 r room owner,power r.sort.level⟩

theorem affordable {r : Request} {bill : Cost} (h : Envelope r.sort.level bill) :
    2+2*(bill.tree+bill.line) ≤ quote r := by
  have e := envelope h
  have A := e.1
  have B := e.2
  change _ ≤ 2+2*((finiteByRank r.sort.level).tree+(finiteByRank r.sort.level).line)
  omega

end StockLegacyReadBudget
