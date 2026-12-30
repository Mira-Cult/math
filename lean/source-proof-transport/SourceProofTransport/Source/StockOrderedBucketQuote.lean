import SourceProofTransport.Source.StockTermChildSize
import SourceProofTransport.Source.StockTermBucketsTotal
import SourceProofTransport.Source.StockRosterQuoteFold
import SourceProofTransport.Source.StockNumberProfileCore

/-! Charge the *actual* old Fill, independently of provisioning or
lower-work generation. Each accepted lookup is pinned by ID and header,
and every passive branch contributes. -/
namespace StockOrderedBucketQuote
open Z3Source RichGentzen
open StockSealedRelationTermSelf StockTermRelationBuckets StockBucketOrderedFill
open StockTermFillCost StockRankPlanQuote StockNumberProfileCore
open StockLegacyNumericQuote (trees lines)
open StockLegacyReadBudget (Cost)

def Included (D : List Done) (S F : Nat) : Prop :=
  ∀ d ∈ D, cost d.tree ≤ reserve S F d.job.request.sort.level

theorem lookupOwn {D : List Done} {i : Nat} {d : Done} (h : lookup i D = some d) : d ∈ D :=
  List.mem_of_find?_eq_some h

theorem collectCosts {k : Nat} {D : List Done} {i : Nat} {rs : List Request} {S F rank : Nat}
    (present : Picks k D i rs) (meter : Included D S F)
    (lower : ∀ r ∈ rs, r.sort.level ≤ rank) :
    ∃ q : Cost, Costs D i rs q ∧ q.tree+q.line ≤ rs.length*reserve S F rank := by
  induction rs generalizing i with
  | nil => exact ⟨⟨0,0⟩,.none _,by simp⟩
  | cons r rs ih =>
    obtain ⟨t,lookup',valid⟩ := present.2.1
    obtain ⟨q,prior,sub⟩ := ih present.2.2 (fun r m => lower r (List.Mem.tail _ m))
    have owned := meter ⟨⟨i,r⟩,t⟩ (lookupOwn lookup')
    have within := Nat.le_trans owned (monotone S F (lower r (List.Mem.head _)))
    refine ⟨Cost.add ⟨trees t,lines t⟩ q,.one lookup' prior,?_⟩
    simp only [Cost.add,List.length_cons,Nat.add_mul,Nat.one_mul]
    change trees t+lines t ≤ _ at within
    omega

theorem filledBound {k rank : Nat} {D : List Done} {i : Nat} {C : Br} {p : Sketch} {rs : List Request}
    {S F : Nat}
    (shape : Shape k rank C p rs) (present : Picks k D i rs) (meter : Included D S F) :
    ∃ t, fillPinned D rank C p (jobsFrom i rs) = some (t,[]) ∧
      cost t ≤ skTrees p+skLines p+rs.length*reserve S F rank := by
  have lower : ∀ r ∈ rs, r.sort.level ≤ rank := fun r seen =>
    Nat.le_of_lt (StockBucketRosterProof.lowerOfRoster (shapeRoster shape) r seen)
  obtain ⟨q,line,spent⟩ := collectCosts present meter lower
  obtain ⟨t,h,H,K⟩ := fillExactCost D shape i [] q line
  rw [List.append_nil] at h
  refine ⟨t,h,?_⟩
  change trees t+lines t ≤ _
  omega

theorem rowBound {k rank : Nat} {D : List Done} {i : Nat} {C : Br} {p : Sketch} {rs : List Request}
    {S F : Nat}
    (shape : Shape k (rank+1) C p rs) (present : Picks k D i rs) (meter : Included D S F)
    (own : skTrees p+skLines p ≤ S) (branches : rs.length ≤ F) :
    ∃ t, fillPinned D (rank+1) C p (jobsFrom i rs) = some (t,[]) ∧
      cost t ≤ reserve S F (rank+1) := by
  have lower : ∀ r ∈ rs, r.sort.level ≤ rank := fun r seen =>
    Nat.le_of_lt_succ (StockBucketRosterProof.lowerOfRoster (shapeRoster shape) r seen)
  obtain ⟨q,line,spent⟩ := collectCosts present meter lower
  obtain ⟨t,h,H,K⟩ := fillExactCost D shape i [] q line
  rw [List.append_nil] at h
  refine ⟨t,h,?_⟩
  have p1 : cost t ≤ S + rs.length*reserve S F rank := by
    change trees t+lines t ≤ _
    omega
  exact Nat.le_trans p1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ branches) _)

theorem oldFilled {k rank : Nat} {D : List Done} {i : Nat} {C : Br} {p : Sketch}
    {rs : List Request} {S F : Nat} {t : Tree}
    (shape : Shape k rank C p rs) (present : Picks k D i rs) (meter : Included D S F)
    (actual : fillPinned D rank C p (jobsFrom i rs) = some (t,[])) :
    cost t ≤ skTrees p+skLines p+rs.length*reserve S F rank := by
  obtain ⟨v,h,bound⟩ := filledBound shape present meter
  have same : t = v := congrArg Prod.fst (Option.some.inj (actual.symm.trans h))
  exact same.symm ▸ bound

#print axioms rowBound
#print axioms oldFilled
end StockOrderedBucketQuote
