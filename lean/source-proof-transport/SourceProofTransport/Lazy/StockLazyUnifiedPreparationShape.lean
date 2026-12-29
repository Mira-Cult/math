import SourceProofTransport.Lazy.StockLazyUnifiedPreparation

set_option warningAsError true

namespace StockLazyUnifiedPreparation
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyLogicalPlan (Walk PaidHop makeRows)
open StockCanonicalArc (Hop Op)
open StockLazyUnifiedFront

def IsSleeve : Op → Prop
  | .notT .. | .notF .. | .andT .. | .allT .. | .fresh .. => True
  | _ => False

inductive IsUnary : List Hop → Prop where
  | nil : IsUnary []
  | cons {op : Hop} {xs : List Hop} : IsSleeve op.op → IsUnary xs → IsUnary (op::xs)

inductive IsJoined : List Hop → List Hop → Prop where
  | fork {a b : E} {i : Option Nat} {xs ys : List Hop} :
      IsUnary xs → IsUnary ys → IsJoined (⟨.andF1 a b,i⟩::xs) (⟨.andF2 a b,i⟩::ys)
  | shared {h : Hop} {xs ys : List Hop} :
      IsSleeve h.op → IsJoined xs ys → IsJoined (h::xs) (h::ys)

theorem sleeveTotal {k : Nat} {site : Z3Source.Site} {n : Nat} {F : Frame} {h : Hop}
    (p : PaidHop k site n F h) (ok : IsSleeve h.op) : ∃ q, sleeve p = some q := by
  cases h with
  | mk op i =>
    cases op <;> first | exact False.elim ok | exact ⟨_,rfl⟩

theorem unaryTotal {R : Root} {k : Nat} {F D : Frame} {site : Z3Source.Site} {n : Nat} {hs : List Hop}
    (w : Walk k site n F hs D) (t : Code R k D) (ok : IsUnary hs) :
    ∃ q, unary w t = some q := by
  induction w with
  | done => exact ⟨t,rfl⟩
  | more p rest ih =>
    cases ok with
    | cons adm tail =>
      obtain ⟨s,one⟩ := sleeveTotal p adm
      obtain ⟨u,many⟩ := ih t tail
      exact ⟨.sleeve s u,by simp [unary,one,many,Option.bind_eq_bind]⟩

theorem forkTotal {R : Root} {k : Nat} {F : Frame} {site : Z3Source.Site} {n : Nat} {a b : E} {i : Option Nat}
    (l : PaidHop k site n F ⟨.andF1 a b,i⟩) (r : PaidHop k site n F ⟨.andF2 a b,i⟩)
    (L : Code R k (makeRows site F n [neg a] ++ F))
    (K : Code R k (makeRows site F n [neg b] ++ F)) : ∃ q, joinFork l r L K = some q := by
  unfold joinFork
  first | exact ⟨_,rfl⟩ | simp

theorem mergeTotal {R : Root} {k : Nat} {site : Z3Source.Site} {n : Nat} {F D P : Frame} {ls rs : List Hop}
    (l : Walk k site n F ls D) (r : Walk k site n F rs P)
    (L : Code R k D) (K : Code R k P) (ok : IsJoined ls rs) :
    ∃ q, merge l r L K = some q := by
  induction ok generalizing n F with
  | fork Adm Bdm =>
    cases l with
    | more p u =>
      cases r with
      | more q v =>
        obtain ⟨x,left⟩ := unaryTotal u L Adm
        obtain ⟨y,right⟩ := unaryTotal v K Bdm
        obtain ⟨f,join⟩ := forkTotal p q x y
        exact ⟨f,by simp [merge,left,right,join,Option.bind_eq_bind]⟩
  | shared adm _ ih =>
    cases l with
    | more p u =>
      cases r with
      | more q v =>
        obtain ⟨s,one⟩ := sleeveTotal p adm
        obtain ⟨t,joined⟩ := ih u v
        exact ⟨.sleeve s t,by simp [merge,one,joined,Option.bind_eq_bind]⟩

#print axioms unaryTotal
#print axioms mergeTotal
end StockLazyUnifiedPreparation
