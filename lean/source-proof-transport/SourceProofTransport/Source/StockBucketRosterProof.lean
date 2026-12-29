import SourceProofTransport.Source.StockTermRelationBuckets

/-! Independent unrun first Lean slice of bucket totality. Roster is a
structural input certificate, not a packaged equation about the output
of collect. No arithmetic proof, preparation result, or runtime supplied. -/
namespace StockBucketRosterProof
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf
open StockTermRelationBuckets

/-- Expected well-scoped hole roster, in constructor order.
Literal checker legality is proved separately by the material kit. -/
inductive Roster (rank : Nat) : Br → Sketch → List Request → Prop where
  | ready {C : Br} (p : Tree) : Roster rank C (.ready p) []
  | hole (r : Request) (lower : r.sort.level < rank) :
      Roster rank r.roof (.hole r) [r]
  | notT {C q rs} (a : E) (h : Roster rank (neg a::C) q rs) :
      Roster rank C (.notT a q) rs
  | notF {C q rs} (a : E) (h : Roster rank (pos a::C) q rs) :
      Roster rank C (.notF a q) rs
  | andT {C q rs} (a b : E) (h : Roster rank (pos a::pos b::C) q rs) :
      Roster rank C (.andT a b q) rs
  | andF {C l r ls rs} (a b : E)
      (hL : Roster rank (neg a::C) l ls) (hR : Roster rank (neg b::C) r rs) :
      Roster rank C (.andF a b l r) (ls ++ rs)
  | allT {C q rs} (s : Nat) (a w : E)
      (h : Roster rank (pos (E.plug w 0 a)::C) q rs) :
      Roster rank C (.allT s a w q) rs
  | fresh {C q rs} (s : Nat) (a : E) (n : Nat)
      (h : Roster rank (neg (E.plug (.p s n) 0 a)::C) q rs) :
      Roster rank C (.fresh s a n q) rs

/-- Exact collector success (not merely a proof of existence of some
compatible roster), by input-side structural induction. -/
theorem collectOfRoster {rank : Nat} {C : Br} {p : Sketch} {rs : List Request}
    (h : Roster rank C p rs) : collect rank C p = some rs := by
  induction h with
  | ready p => rfl
  | hole r lower => simp [collect,lower]
  | notT _ _ ih | notF _ _ ih => simpa only [collect] using ih
  | andT _ _ _ ih => simpa only [collect] using ih
  | andF _ _ _ _ hl hr => simp [collect,hl,hr]
  | allT _ _ _ _ ih | fresh _ _ _ _ ih => simpa only [collect] using ih

theorem lowerOfRoster {rank : Nat} {C : Br} {p : Sketch} {rs : List Request}
    (h : Roster rank C p rs) : ∀ r ∈ rs, r.sort.level < rank := by
  induction h with
  | ready p => simp
  | hole r lower =>
    intro x hx
    have e : x = r := List.mem_singleton.mp hx
    subst x
    exact lower
  | notT _ _ ih | notF _ _ ih | andT _ _ _ ih
  | allT _ _ _ _ ih | fresh _ _ _ _ ih => exact ih
  | andF _ _ _ _ hl hr =>
    intro r h
    rcases List.mem_append.mp h with v | v
    · exact hl r v
    · exact hr r v

end StockBucketRosterProof
