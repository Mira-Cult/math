import SourceProofTransport.Source.StockHigherScopedOperandSolve
import SourceProofTransport.Source.StockPrepareHigherOne
import SourceProofTransport.Source.StockRankZeroBatch

/-! Finite dry closure of a typed unchanged batch request. All descendant
headers exist before any higher material is chosen. A base certificate is
a single Nat proof constructor, not output of either batch traversal. -/
namespace StockTypedBucketClosure
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockBucketOrderedFill
open StockHigherScopedOperand StockBucketTinyProof
open StockTermRelationBuckets (Job Cell Agenda)

inductive Ready (k : Nat) : Request → Prop where
  | zero {r : Request} {p : Tree} : NatPremises k r p → Ready k r
  | lower {r : Request} {t : SortTy} {sk : Sketch} {rs : List Request} :
    r.sort = .set t → r.sort.level < k → well k r.roof = true →
    prepare k r = some sk → Shape k r.sort.level r.roof sk rs →
    (∀ q ∈ rs, TypedRequest k q) → (∀ q ∈ rs, Ready k q) → Ready k r

theorem typed {k : Nat} {r : Request} (h : Code k r) (w : well k r.roof = true) :
    TypedRequest k r := by
  obtain ⟨x,y,g,scope,ok,row⟩ := h
  exact ⟨w,x,y,g,ends scope,ok,(types scope).1,(types scope).2,row⟩

theorem closed {k : Nat} (hk : 1 < k) (fuel : Nat) {r : Request}
    (bound : r.sort.level < fuel) (level : r.sort.level < k)
    (w : well k r.roof = true) (h : Code k r) : Ready k r := by
  induction fuel generalizing r with
  | zero => omega
  | succ n ih =>
    cases form : r.sort with
    | nat =>
      obtain ⟨t,here⟩ := StockHigherScopedOperand.zero hk form w h
      exact .zero here
    | set t =>
      have f : t.level < k := by rw [form] at level; change t.level+1 < k at level; omega
      obtain ⟨sk,rs,entry,shape,each⟩ := StockScopedDescChildren.exactChildStep f form (higher form h) w
      have shape' : Shape k r.sort.level r.roof sk rs := form ▸ shape
      refine .lower form level w entry shape' (fun q hq => typed (legacy (each q hq).2.1) (each q hq).2.2) ?_
      intro q hit
      obtain ⟨kind,old,roof⟩ := each q hit
      have small : q.sort.level < n := by
        rw [form] at bound
        change t.level+1 < n+1 at bound
        rw [kind]
        exact Nat.lt_of_succ_lt_succ bound
      have new : Code k q := legacy old
      exact ih small (kind.symm ▸ f) roof new

theorem dry {k rank : Nat} {C : Br} {sk : Sketch} {rs : List Request} (hk : 1 < k)
    (cap : rank ≤ k) (shape : Shape k rank C sk rs) (roof : well k C = true)
    (h : ∀ q ∈ rs, Code k q) :
    StockTermRelationBuckets.collect rank C sk = some rs ∧
    ∀ q ∈ rs, TypedRequest k q ∧ Ready k q := by
  refine ⟨StockBucketRosterProof.collectOfRoster (shapeRoster shape),?_⟩
  intro q hit
  have w := StockShapeWell.each shape roof q hit
  have low := Nat.lt_of_lt_of_le (StockBucketRosterProof.lowerOfRoster (shapeRoster shape) q hit) cap
  exact ⟨typed (h q hit) w,closed hk k low low w (h q hit)⟩

end StockTypedBucketClosure
