import SourceProofTransport.Source.StockNatPlanLicense
import SourceProofTransport.Source.StockGroundSource
import SourceProofTransport.Source.StockShapeWell

/-! Generic geometric constructors for the exact authored NatMatrixCov
plan. All install paths and signed scopes are preserved under logical
composition, without evaluating any NatPair result. -/
namespace StockNatCovGeometry
open Z3Source RichGentzen RichGentzen.Signed StockNatMatrixCov
open StockNatPlanShape StockNatPlanUnary StockGroundTarget
open StockPALeavesSymbolicThree (rightF leftT)
open StockPALeavesSymbolicSix (rightT)

def Valid (k : Nat) (C : Br) (p : Plan) : Prop := Shape k C p.draft p.holes

theorem wrap {k : Nat} {C : Br} {w : Wrap} {p : Plan} (h : checkHead k C w) (q : Valid k (scope w C) p) :
    Valid k C (one [0] (encode w) p) := .wrap h q

theorem notT {k : Nat} {C : Br} {a : E} {p : Plan} (h : pos (.neg a) ∈ C)
    (q : Valid k (neg a::C) p) : Valid k C (StockNatMatrixCov.notT a p) := wrap (w := .notT a) h q

theorem notF {k : Nat} {C : Br} {a : E} {p : Plan} (h : neg (.neg a) ∈ C)
    (q : Valid k (pos a::C) p) : Valid k C (StockNatMatrixCov.notF a p) := wrap (w := .notF a) h q

theorem andT {k : Nat} {C : Br} {a b : E} {p : Plan} (h : pos (.conj a b) ∈ C)
    (q : Valid k (pos a::pos b::C) p) : Valid k C (StockNatMatrixCov.andT a b p) := wrap (w := .andT a b) h q

theorem andF {k : Nat} {C : Br} {a b : E} {p q : Plan} (h : neg (.conj a b) ∈ C)
    (l : Valid k (neg a::C) p) (r : Valid k (neg b::C) q) :
    Valid k C (StockNatMatrixCov.andF a b p q) := .andF h l r

theorem allT {k s : Nat} {C : Br} {a x : E} {p : Plan} (h : pos (.all s a) ∈ C)
    (ty : OK k [] x (.obj s))
    (q : Valid k (pos (E.plug x 0 a)::C) p) : Valid k C (StockNatMatrixCov.allT s a x p) :=
  wrap (w := .allT s a x) ⟨h,ty⟩ q

theorem fresh {k s n : Nat} {C : Br} {a : E} {p : Plan} (h : neg (.all s a) ∈ C)
    (ty : bound C ≤ n)
    (q : Valid k (neg (E.plug (.p s n) 0 a)::C) p) : Valid k C (StockNatMatrixCov.fresh s a n p) :=
  wrap (w := .fresh s a n) ⟨h,ty⟩ q

theorem impF {k : Nat} {C : Br} {a b : E} {p : Plan} (h : neg (.arr a b) ∈ C)
    (q : Valid k (rightF a b C) p) : Valid k C (StockNatMatrixCov.withImpF a b p) := by
  have v := notF h (andT (List.Mem.head _) (notT (List.Mem.tail _ (List.Mem.head _)) q))
  simpa only [Valid,StockNatMatrixCov.notT,StockNatMatrixCov.notF,StockNatMatrixCov.andT,
    withImpF,one,attach,List.map_map,List.cons_append,List.nil_append,Function.comp_def,StockPALeavesSymbolicThree.impF] using v

theorem impT {k : Nat} {C : Br} {a b : E} {p q : Plan} (h : pos (.arr a b) ∈ C)
    (l : Valid k (leftT a b C) p) (r : Valid k (rightT a b C) q) :
    Valid k C (StockNatMatrixCov.withImpT a b p q) := by
  have v := notT h (andF (List.Mem.head _) l (notF (List.Mem.head _) r))
  simpa only [Valid,StockNatMatrixCov.notT,StockNatMatrixCov.notF,StockNatMatrixCov.andF,
    withImpT,one,two,attach,List.map_map,List.map_append,List.cons_append,List.nil_append,Function.comp_def,StockPALeavesSymbolicThree.impT]
    using v

theorem identity {k : Nat} {C : Br} {a : E} (ty : OK k [] a .fm)
    (h : pos a ∈ C) (j : neg a ∈ C) : Valid k C (ready (StockCanonicalSpec.identity a C)) :=
  .ready (StockCanonicalSpec.identity_check ty h j)

theorem preparedNeg {k : Nat} {C : Br} {l r : E} {p : Plan}
    (in' : pos (.neg l) ∈ C) (out : neg (.neg r) ∈ C)
    (child : Valid k (pos r::neg l::C) p) :
    Valid k C (StockNatMatrixCov.notT l (StockNatMatrixCov.notF r p)) :=
  notT in' (notF (List.Mem.tail _ out) child)

theorem preparedAnd {k : Nat} {C : Br} {l r x y : E} {p q : Plan}
    (in' : pos (.conj l r) ∈ C) (out : neg (.conj x y) ∈ C)
    (left : Valid k (neg x::pos l::pos r::C) p)
    (right : Valid k (neg y::pos l::pos r::C) q) :
    Valid k C (StockNatMatrixCov.andT l r (StockNatMatrixCov.andF x y p q)) :=
  andT in' (andF (List.Mem.tail _ (List.Mem.tail _ out)) left right)

theorem preparedImp {k : Nat} {C : Br} {l r x y : E} {p q : Plan}
    (in' : pos (.arr l r) ∈ C) (out : neg (.arr x y) ∈ C)
    (left : let F := pos x::pos (.neg y)::pos (.conj x (.neg y))::neg (.conj l (.neg r))::C
      Valid k (neg l::F) p)
    (right : let F := pos x::pos (.neg y)::pos (.conj x (.neg y))::neg (.conj l (.neg r))::C
      Valid k (neg y::pos r::neg (.neg r)::F) q) :
    let AL := E.conj l (.neg r)
    let AR := E.conj x (.neg y)
    Valid k C (StockNatMatrixCov.notT AL (StockNatMatrixCov.notF AR (StockNatMatrixCov.andT x (.neg y)
      (StockNatMatrixCov.andF l (.neg r) p (StockNatMatrixCov.notF r (StockNatMatrixCov.notT y q)))))) := by
  apply notT in'
  apply notF (List.Mem.tail _ out)
  apply andT (List.Mem.head _)
  apply andF (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) left
  exact notF (List.Mem.head _) (notT (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) right)

theorem preparedOr {k : Nat} {C : Br} {l r x y : E} {p q : Plan}
    (in' : pos (.neg (.conj (.neg l) (.neg r))) ∈ C)
    (out : neg (.neg (.conj (.neg x) (.neg y))) ∈ C)
    (left : let F := pos (.neg x)::pos (.neg y)::pos (.conj (.neg x) (.neg y))::neg (.conj (.neg l) (.neg r))::C
      Valid k (neg x::pos l::neg (.neg l)::F) p)
    (right : let F := pos (.neg x)::pos (.neg y)::pos (.conj (.neg x) (.neg y))::neg (.conj (.neg l) (.neg r))::C
      Valid k (neg y::pos r::neg (.neg r)::F) q) :
    let AL := E.conj (.neg l) (.neg r)
    let AR := E.conj (.neg x) (.neg y)
    Valid k C (StockNatMatrixCov.notT AL (StockNatMatrixCov.notF AR
      (StockNatMatrixCov.andT (.neg x) (.neg y) (StockNatMatrixCov.andF (.neg l) (.neg r)
        (StockNatMatrixCov.notF l (StockNatMatrixCov.notT x p))
        (StockNatMatrixCov.notF r (StockNatMatrixCov.notT y q)))))) := by
  apply notT in'
  apply notF (List.Mem.tail _ out)
  apply andT (List.Mem.head _)
  apply andF (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  · exact notF (List.Mem.head _) (notT (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) left)
  · exact notF (List.Mem.head _) (notT (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) right)

end StockNatCovGeometry
