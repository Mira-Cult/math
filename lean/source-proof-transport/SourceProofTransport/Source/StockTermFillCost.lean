import SourceProofTransport.Source.StockBucketOrderedFill
import SourceProofTransport.Source.StockLegacyNumericQuote

/-! Exact compositional tariff of the actual current term-relation
rank-bucket filler. This is distinct from the legacy read-only filler.
An independent base recipe supplies each ready literal's census. -/
namespace StockTermFillCost
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockBucketOrderedFill StockTermRelationBuckets
open StockLegacyNumericQuote (trees lines)
open StockLegacyReadBudget (Cost)

def skTrees : Sketch → Nat
  | .ready t => trees t
  | .hole _ => 0
  | .andF _ _ p q => 1+skTrees p+skTrees q
  | .notT _ p | .notF _ p | .andT _ _ p | .allT _ _ _ p | .fresh _ _ _ p => 1+skTrees p

def skLines : Sketch → Nat
  | .ready t => lines t
  | .hole _ => 0
  | .andF _ _ p q => skLines p+skLines q
  | .notT _ p | .notF _ p | .andT _ _ p | .allT _ _ _ p | .fresh _ _ _ p => skLines p

inductive Costs (D : List Done) : Nat → List Request → Cost → Prop where
  | none (i : Nat) : Costs D i [] ⟨0,0⟩
  | one {i : Nat} {r : Request} {rs : List Request} {t : Tree} {q : Cost} :
    lookup i D = some ⟨⟨i,r⟩,t⟩ → Costs D (i+1) rs q →
    Costs D i (r::rs) (Cost.add ⟨trees t,lines t⟩ q)

theorem divide {D : List Done} (rs qs : List Request) {i : Nat} {c : Cost}
    (h : Costs D i (rs++qs) c) :
    ∃ p q, Costs D i rs p ∧ Costs D (past i rs) qs q ∧ c = Cost.add p q := by
  induction rs generalizing i c with
  | nil =>
    refine ⟨⟨0,0⟩,c,.none _,h,?_⟩
    cases c <;> simp [Cost.add]
  | cons r rs ih =>
    cases h with
    | @one _ _ _ t q e rem =>
      obtain ⟨p,z,L,R,count⟩ := ih rem
      refine ⟨Cost.add ⟨trees t,lines t⟩ p,z,.one e L,R,?_⟩
      rw [count]
      unfold Cost.add
      simp [Nat.add_assoc]

theorem fillExactCost {k rank : Nat} {C : Br} {code : Sketch} {rs : List Request}
    (D : List Done) (h : Shape k rank C code rs) :
    ∀ (i : Nat) (suffix : List Job) (charge : Cost), Costs D i rs charge →
      ∃ t, fillPinned D rank C code (jobsFrom i rs ++ suffix) = some (t,suffix) ∧
        trees t = skTrees code+charge.tree ∧ lines t = skLines code+charge.line := by
  induction h with
  | ready t _ =>
    intro i suffix bill cost
    cases cost
    exact ⟨t,rfl,by simp [skTrees],by simp [skLines]⟩
  | hole r lower =>
    intro i suffix bill cost
    cases cost with
    | @one _ _ _ t q e tail =>
      cases tail
      exact ⟨t,by simp [fillPinned,jobsFrom,e,lower,StockBucketTinyProof.requestSelf],by simp [skTrees,Cost.add],by simp [skLines,Cost.add]⟩
  | notT a _ _ ih =>
    intro i suf c cb
    obtain ⟨t,e,j,l⟩ := ih i suf c cb
    exact ⟨.notT a t,by simp [fillPinned,e],by simp [trees,skTrees,j,Nat.add_assoc],by simp [lines,skLines,l]⟩
  | notF a _ _ ih =>
    intro i suf c cb
    obtain ⟨t,e,j,l⟩ := ih i suf c cb
    exact ⟨.notF a t,by simp [fillPinned,e],by simp [trees,skTrees,j,Nat.add_assoc],by simp [lines,skLines,l]⟩
  | andT a b _ _ ih =>
    intro i suf c cb
    obtain ⟨t,e,j,l⟩ := ih i suf c cb
    exact ⟨.andT a b t,by simp [fillPinned,e],by simp [trees,skTrees,j,Nat.add_assoc],by simp [lines,skLines,l]⟩
  | allT s a w _ _ _ ih =>
    intro i suf c cb
    obtain ⟨t,e,j,l⟩ := ih i suf c cb
    exact ⟨.allT s a w t,by simp [fillPinned,e],by simp [trees,skTrees,j,Nat.add_assoc],by simp [lines,skLines,l]⟩
  | fresh s a n _ _ _ ih =>
    intro i suf c cb
    obtain ⟨t,e,j,l⟩ := ih i suf c cb
    exact ⟨.fresh s a n t,by simp [fillPinned,e],by simp [trees,skTrees,j,Nat.add_assoc],by simp [lines,skLines,l]⟩
  | @andF C p q rs qs a b _ _ _ il ir =>
    intro i suf c cb
    obtain ⟨pl,ql,L,R,rfl⟩ := divide rs qs cb
    obtain ⟨p',e,j,l⟩ := il i (jobsFrom (past i rs) qs++suf) pl L
    obtain ⟨q',f,u,v⟩ := ir (past i rs) suf ql R
    refine ⟨.andF a b p' q',?_,?_,?_⟩
    · simp [fillPinned,jobsAppend,List.append_assoc,e,f]
    · simp only [trees,skTrees,Cost.add,j,u]
      omega
    · simp only [lines,skLines,Cost.add,l,v]
      omega

end StockTermFillCost
