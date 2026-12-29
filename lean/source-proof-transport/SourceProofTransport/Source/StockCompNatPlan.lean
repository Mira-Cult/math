import SourceProofTransport.Source.StockCompNatDirections
import SourceProofTransport.Source.StockCompNatNeed
import SourceProofTransport.Source.StockCompLiteralJoin

/-! Original private syntax planner equations, exposed only as theorem
results (no replacement evaluator or source tape). -/
namespace StockCompNatPlan
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope (Request nominal)
open StockCompSourceEntrance StockCompGoodRosters StockCompNatDirections
open StockCompCanonicalDirect
open StockNatMatrixCov (Plan)
open Lean in
local macro "compImpl(" t:ident ")" : term => do
  pure (← StockCompCanonicalDirect.internalIdent t.getId)

def covPort (r : Request) (a : Fm) (v : Bool) (p : Plan) : Code :=
  let X := x r .nat a
  let Y := y r .nat a
  .andT (.number X) (.conj (.number Y) (.eq X Y)) (.andT (.number Y) (.eq X Y)
    (.request (.nat (observed r a v) p)))

def direction (r : Request) (a : Fm) (v : Bool) (p : Plan) : Code :=
  let B := E.conj (g .nat) (matrix r .nat a)
  let X := l r .nat a v
  let Y := u r .nat a v
  let GX := E.number X
  let GY := E.number Y
  let ax := bodyX r .nat a v
  let ay := bodyY r .nat a v
  .betaT 0 B X (.andT GX ax (.betaF 0 B Y (.andF GY ay (.request (.good (StockCompNatNeed.need r a v))) (covPort r a v p))))

def good (r : Request) (a : Fm) (p q : Plan) : Code :=
  .fresh 0 (.all 0 (b0 r .nat a)) (bound (goodRoof r .nat a))
    (.fresh 0 (b1 r .nat a) (bound (F0 r .nat a))
      (negImp (cross r .nat a) (pair r .nat a)
        (.andF (fst r .nat a) (snd r .nat a)
          (negImp (mX r .nat a) (mY r .nat a) (direction r a false p))
          (negImp (mY r .nat a) (mX r .nat a) (direction r a true q)))))

def blueprint (r : Request) (a : Fm) (p q : Plan) : Blueprint :=
  let U := E.all 1 (.neg (sh r .nat a))
  let W := E.plug (w r .nat a) 0 (sh r .nat a)
  ⟨r,w r .nat a,matrix r .nat a,gd r .nat a,spec r .nat a,
    .notF U (.allT 1 (.neg (sh r .nat a)) (w r .nat a)
      (.notT W (.andF (gd r .nat a) (spec r .nat a) (good r a p q)
        (.literal (StockCanonicalSpec.buildCanonicalSpec 0 (g .nat) (matrix r .nat a) (roof r .nat a))))))⟩

def Local (r : Request) (a : Fm) (v : Bool) (p : Plan) (out : Tree) : Prop :=
  compImpl(natDirection) r a (x r .nat a) (y r .nat a) v (Hi r .nat a v) 11 3 0 =
    some (covPort r a v p) ∧
  StockNatMatrixCov.solve r.context.length (observed r a v) p = some out ∧
  out.audit r.context.length (observed r a v) = true

theorem localMaterial {r : Request} {a : Fm} (h : Original r .nat a) (v : Bool) :
    ∃ p out, Local r a v p out :=
  ingress h v

theorem directionEq {r : Request} {a : Fm} {v : Bool} {p : Plan} {o : Tree} (H : Local r a v p o) :
    compImpl(direction) r .nat a (matrix r .nat a) (x r .nat a) (y r .nat a) v (C r .nat a v) =
      some (direction r a v p) := by
  let X := l r .nat a v
  let Y := u r .nat a v
  let B := E.conj (g .nat) (matrix r .nat a)
  obtain ⟨c,lo,_,p3,p0⟩ := exactPorts r .nat a v
  have flag : (StockSealedRelationTermSelf.atPort (C r .nat a v) 6 (pos (cross r .nat a)) &&
    StockSealedRelationTermSelf.atPort (Lo r .nat a v) 11 (pos (cross r .nat a)) &&
    StockSealedRelationTermSelf.atPort (Hi r .nat a v) 3 (pos (bodyX r .nat a v)) &&
    StockSealedRelationTermSelf.atPort (Hi r .nat a v) 0 (neg (bodyY r .nat a v))) = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true c,decide_eq_true lo⟩,decide_eq_true p3⟩,decide_eq_true p0⟩
  change (if !(StockSealedRelationTermSelf.atPort (C r .nat a v) 6 (pos (cross r .nat a)) &&
    StockSealedRelationTermSelf.atPort (Lo r .nat a v) 11 (pos (cross r .nat a)) &&
    StockSealedRelationTermSelf.atPort (Hi r .nat a v) 3 (pos (bodyX r .nat a v)) &&
    StockSealedRelationTermSelf.atPort (Hi r .nat a v) 0 (neg (bodyY r .nat a v))) then none else
    (compImpl(natDirection) r a (x r .nat a) (y r .nat a) v (Hi r .nat a v) 11 3 0).bind
      (fun code => some (Code.betaT 0 B X (.andT (.number X) (bodyX r .nat a v)
        (.betaF 0 B Y (.andF (.number Y) (bodyY r .nat a v)
          (.request (.good (StockCompNatNeed.need r a v))) code)))))) = _
  rw [flag]
  change (compImpl(natDirection) r a (x r .nat a) (y r .nat a) v (Hi r .nat a v) 11 3 0).bind _ = _
  rw [H.1]
  rfl

theorem goodEq {r : Request} {a : Fm} {p q : Plan} {P Q : Tree}
    (L : Local r a false p P) (R : Local r a true q Q) :
    compImpl(goodCode) r .nat a (matrix r .nat a) (w r .nat a) (goodRoof r .nat a) =
      some (good r a p q) := by
  change (compImpl(direction) r .nat a (matrix r .nat a) (x r .nat a) (y r .nat a) false (C r .nat a false)).bind
    (fun f => (compImpl(direction) r .nat a (matrix r .nat a) (x r .nat a) (y r .nat a) true (C r .nat a true)).bind
      (fun g => some (Code.fresh 0 (.all 0 (b0 r .nat a)) (bound (goodRoof r .nat a))
        (.fresh 0 (b1 r .nat a) (bound (F0 r .nat a)) (negImp (cross r .nat a) (pair r .nat a)
          (.andF (fst r .nat a) (snd r .nat a) (negImp (mX r .nat a) (mY r .nat a) f)
            (negImp (mY r .nat a) (mX r .nat a) g))))))) = _
  rw [directionEq L,Option.bind_some,directionEq R]
  rfl

end StockCompNatPlan
