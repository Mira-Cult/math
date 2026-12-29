import SourceProofTransport.Source.StockCompSetPrepared
import SourceProofTransport.Source.StockCompLiteralJoin

/-! Exact unmodified higher-sort Comp planning, complete up to the four
typed material calls. -/
namespace StockCompSetPlan
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope (Request Root Sealed nominal)
open StockCompSourceEntrance StockCompGoodRosters StockCompSetPrepared
open StockCompCanonicalDirect
open StockSetMatrixCov (Plan)
open Lean in
local macro "compImpl(" t:ident ")" : term => do
  pure (← StockCompCanonicalDirect.internalIdent t.getId)

def covPort (r : Request) (t : SortTy) (a : Fm) (v : Bool) (p : Plan) : Code :=
  .request (.set (Hi r (.set t) a v) p)

def direction (r : Request) (t : SortTy) (a : Fm) (v : Bool) (p : Plan) : Code :=
  let B := E.conj (g (.set t)) (matrix r (.set t) a)
  let X := l r (.set t) a v
  let Y := u r (.set t) a v
  let GX := E.guard (.set t) X
  let GY := E.guard (.set t) Y
  let ax := bodyX r (.set t) a v
  let ay := bodyY r (.set t) a v
  .betaT (t.level+1) B X (.andT GX ax (.betaF (t.level+1) B Y (.andF GY ay (.request (.good (need r t a v))) (covPort r t a v p))))

def good (r : Request) (t : SortTy) (a : Fm) (p q : Plan) : Code :=
  .fresh (t.level+1) (.all (t.level+1) (b0 r (.set t) a)) (bound (goodRoof r (.set t) a))
    (.fresh (t.level+1) (b1 r (.set t) a) (bound (F0 r (.set t) a))
      (negImp (cross r (.set t) a) (pair r (.set t) a)
        (.andF (fst r (.set t) a) (snd r (.set t) a)
          (negImp (mX r (.set t) a) (mY r (.set t) a) (direction r t a false p))
          (negImp (mY r (.set t) a) (mX r (.set t) a) (direction r t a true q)))))

def blueprint (r : Request) (t : SortTy) (a : Fm) (p q : Plan) : Blueprint :=
  let U := E.all (t.level+2) (.neg (sh r (.set t) a))
  let W := E.plug (w r (.set t) a) 0 (sh r (.set t) a)
  ⟨r,w r (.set t) a,matrix r (.set t) a,gd r (.set t) a,spec r (.set t) a,
    .notF U (.allT (t.level+2) (.neg (sh r (.set t) a)) (w r (.set t) a)
      (.notT W (.andF (gd r (.set t) a) (spec r (.set t) a) (good r t a p q)
        (.literal (StockCanonicalSpec.buildCanonicalSpec (t.level+1) (g (.set t)) (matrix r (.set t) a) (roof r (.set t) a))))))⟩

def Local (r : Request) (t : SortTy) (a : Fm) (v : Bool) (p : Plan) : Prop :=
  compImpl(covDirection) r (.set t) a (x r (.set t) a) (y r (.set t) a) v (Hi r (.set t) a v) 11 3 0 =
    some (covPort r t a v p)

theorem directionEq {r : Request} {t : SortTy} {a : Fm} {v : Bool} {p : Plan} (H : Local r t a v p) :
    compImpl(direction) r (.set t) a (matrix r (.set t) a) (x r (.set t) a) (y r (.set t) a) v (C r (.set t) a v) =
      some (direction r t a v p) := by
  let X := l r (.set t) a v
  let Y := u r (.set t) a v
  let B := E.conj (g (.set t)) (matrix r (.set t) a)
  obtain ⟨c,lo,_,p3,p0⟩ := exactPorts r (.set t) a v
  have flag : (StockSealedRelationTermSelf.atPort (C r (.set t) a v) 6 (pos (cross r (.set t) a)) &&
    StockSealedRelationTermSelf.atPort (Lo r (.set t) a v) 11 (pos (cross r (.set t) a)) &&
    StockSealedRelationTermSelf.atPort (Hi r (.set t) a v) 3 (pos (bodyX r (.set t) a v)) &&
    StockSealedRelationTermSelf.atPort (Hi r (.set t) a v) 0 (neg (bodyY r (.set t) a v))) = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true c,decide_eq_true lo⟩,decide_eq_true p3⟩,decide_eq_true p0⟩
  change (if !(StockSealedRelationTermSelf.atPort (C r (.set t) a v) 6 (pos (cross r (.set t) a)) &&
    StockSealedRelationTermSelf.atPort (Lo r (.set t) a v) 11 (pos (cross r (.set t) a)) &&
    StockSealedRelationTermSelf.atPort (Hi r (.set t) a v) 3 (pos (bodyX r (.set t) a v)) &&
    StockSealedRelationTermSelf.atPort (Hi r (.set t) a v) 0 (neg (bodyY r (.set t) a v))) then none else
    (compImpl(covDirection) r (.set t) a (x r (.set t) a) (y r (.set t) a) v (Hi r (.set t) a v) 11 3 0).bind
      (fun code => some (Code.betaT (t.level+1) B X (.andT (.guard (.set t) X) (bodyX r (.set t) a v)
        (.betaF (t.level+1) B Y (.andF (.guard (.set t) Y) (bodyY r (.set t) a v)
          (.request (.good (need r t a v))) code)))))) = _
  rw [flag]
  change (compImpl(covDirection) r (.set t) a (x r (.set t) a) (y r (.set t) a) v (Hi r (.set t) a v) 11 3 0).bind _ = _
  rw [H]
  rfl

theorem goodEq {r : Request} {t : SortTy} {a : Fm} {p q : Plan} 
    (L : Local r t a false p) (R : Local r t a true q) :
    compImpl(goodCode) r (.set t) a (matrix r (.set t) a) (w r (.set t) a) (goodRoof r (.set t) a) =
      some (good r t a p q) := by
  change (compImpl(direction) r (.set t) a (matrix r (.set t) a) (x r (.set t) a) (y r (.set t) a) false (C r (.set t) a false)).bind
    (fun f => (compImpl(direction) r (.set t) a (matrix r (.set t) a) (x r (.set t) a) (y r (.set t) a) true (C r (.set t) a true)).bind
      (fun g => some (Code.fresh (t.level+1) (.all (t.level+1) (b0 r (.set t) a)) (bound (goodRoof r (.set t) a))
        (.fresh (t.level+1) (b1 r (.set t) a) (bound (F0 r (.set t) a)) (negImp (cross r (.set t) a) (pair r (.set t) a)
          (.andF (fst r (.set t) a) (snd r (.set t) a) (negImp (mX r (.set t) a) (mY r (.set t) a) f)
            (negImp (mY r (.set t) a) (mX r (.set t) a) g))))))) = _
  rw [directionEq L,Option.bind_some,directionEq R]
  rfl

def afterPreflight (r : Request) (t : SortTy) (a : Fm) (c : Code) : Blueprint :=
  let W := E.plug (w r (.set t) a) 0 (sh r (.set t) a)
  ⟨r,w r (.set t) a,matrix r (.set t) a,gd r (.set t) a,spec r (.set t) a,
    .notF (.all (t.level+2) (.neg (sh r (.set t) a))) (.allT (t.level+2) (.neg (sh r (.set t) a)) (w r (.set t) a)
      (.notT W (.andF (gd r (.set t) a) (spec r (.set t) a) c
        (.literal (StockCanonicalSpec.buildCanonicalSpec (t.level+1) (g (.set t)) (matrix r (.set t) a) (roof r (.set t) a))))))⟩

theorem preparePreflight {r : Request} {t : SortTy} {a : Fm}
    (h : Original r (.set t) a) (rule : r.rule = .comp (.set t) a) :
    prepareRequest r = (compImpl(goodCode) r (.set t) a (matrix r (.set t) a)
      (w r (.set t) a) (goodRoof r (.set t) a)).bind (fun c => some (afterPreflight r t a c)) := by
  obtain ⟨out,atLast,role,coord,face,hit⟩ := selected h
  change out.row = neg (E.ex (t.level+2) (sh r (.set t) a)) at face
  change StockSealedRelationTermSelf.atPort r.target out.index (neg (E.ex (t.level+2) (sh r (.set t) a))) = true at hit
  have shift := StockCompGroundSourceBridge.matrix_shift (nominal r.scope)
    (StockCompGroundPlug.sealed_nominal r.scope) (.set t) a
  have plug := (shaped h).2
  have min : 1 < r.context.length := by have e := h.level; change t.level+2 < _ at e; omega
  have online : (decide (1 < r.context.length ∧ t.level+2 < r.context.length) && well r.context.length r.target) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨min,h.level⟩,h.wellRoof⟩
  have reseal : ¬ StockTheoryLeafEnvelope.reserve r.root r.sourcePath ≠ some r := fun ref => ref h.owner
  rw [prepareRequest.eq_1]
  rw [ite_eq_right reseal]
  simp only [rule]
  change (r.ports.getLast?).bind _ = _
  rw [atLast]
  change (if !((decide (1 < r.context.length ∧ t.level+2 < r.context.length)) && well r.context.length r.target) then none else _) = _
  rw [online]
  change (if out.source ≠ .result ∨ out.coordinate ≠ .right 0 ∨ out.row ≠ neg (E.ex (t.level+2)
      (StockCompGroundPlug.shell (.set t) (g (.set t)) (StockCompGroundPlug.matLiftAt (nominal r.scope) (.set t) a))) ∨
        StockSealedRelationTermSelf.atPort r.target out.index
          (neg (E.ex (t.level+2) (StockCompGroundPlug.shell (.set t) (g (.set t)) (StockCompGroundPlug.matLiftAt (nominal r.scope) (.set t) a)))) = false ∨
        E.plug (w r (.set t) a) 0 (StockCompGroundPlug.shell (.set t) (g (.set t)) (StockCompGroundPlug.matLiftAt (nominal r.scope) (.set t) a)) ≠
          .conj (gd r (.set t) a) (spec r (.set t) a) then none else _) = _
  rw [shift]
  change (if out.source ≠ .result ∨ out.coordinate ≠ .right 0 ∨
      out.row ≠ neg (E.ex (t.level+2) (sh r (.set t) a)) ∨
      StockSealedRelationTermSelf.atPort r.target out.index (neg (E.ex (t.level+2) (sh r (.set t) a))) = false ∨
      E.plug (w r (.set t) a) 0 (sh r (.set t) a) ≠ .conj (gd r (.set t) a) (spec r (.set t) a)
    then none else _) = _
  have clear : ¬ (out.source ≠ .result ∨ out.coordinate ≠ .right 0 ∨
      out.row ≠ neg (E.ex (t.level+2) (sh r (.set t) a)) ∨
      StockSealedRelationTermSelf.atPort r.target out.index (neg (E.ex (t.level+2) (sh r (.set t) a))) = false ∨
      E.plug (w r (.set t) a) 0 (sh r (.set t) a) ≠ .conj (gd r (.set t) a) (spec r (.set t) a)) := by
    intro bad
    rcases bad with H | H | H | H | H
    · exact H role
    · exact H coord
    · exact H face
    · exact Bool.noConfusion (hit.symm.trans H)
    · exact H plug
  rw [ite_eq_right clear]
  have shiftRaw : form (enter (enter (nominal r.scope) (.set (.set t))) (.set t))
      (a.lift (.set (.set t)) 0) = matrix r (.set t) a := shift
  rw [shiftRaw]
  rfl

theorem prepareEq {r : Request} {t : SortTy} {a : Fm} {p q : Plan}
    (h : Original r (.set t) a) (rule : r.rule = .comp (.set t) a)
    (L : Local r t a false p) (R : Local r t a true q) :
    prepareRequest r = some (blueprint r t a p q) := by
  rw [preparePreflight h rule,goodEq L R]
  rfl

end StockCompSetPlan
