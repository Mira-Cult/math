import SourceProofTransport.Source.StockExtPrepareOne
import SourceProofTransport.Source.StockBucketOrderedFill

/-! A canonical Ext source reduces to one exact diagonal work request.
The ordered bucket-filling theorem can assemble this exterior, once
the lower diagonal *descriptor* is independently accepted. -/
namespace StockExtExteriorShape
open Z3Source RichGentzen RichGentzen.Signed
open StockExtPrepareOne StockGroundTarget StockBucketOrderedFill
open StockSealedRelationTermSelf (impF' diagonal Sketch)
open StockPALeavesSymbolicThree (rightF)
open StockBucketTheoryKits (extPlan)

theorem shiftSecond (t : SortTy) (x : E) (hx : ClosedAt 0 x) :
    E.plug x 1 (E.arr (.guard (.set t) (.slot 0)) (core t (.slot 1) (.slot 0))) =
      E.arr (.guard (.set t) (.slot 0)) (core t x (.slot 0)) := by
  let M := plugAction x hx
  have atZero : M.act 1 (.slot 0) = .slot 0 := M.slot_lt _ _ (by omega)
  have atOne : M.act 1 (.slot 1) = x := rfl
  change M.act 1 (E.arr (.guard (.set t) (.slot 0)) (core t (.slot 1) (.slot 0))) = _
  simp only [E.arr,M.neg,M.conj,mapGuard,mapCore,atZero,atOne]

theorem negImpShape {k rank : Nat} {C : Br} {a b : E} {p : Sketch}
    {rs : List StockSealedRelationTermSelf.Request} (h : neg (E.arr a b) ∈ C)
    (l : Shape k rank (rightF a b C) p rs) :
    Shape k rank C (impF' a b p) rs := by
  exact .notF (.conj a (.neg b)) h
    (.andT a (.neg b) (.head _) (.notT b (by simp) l))

def extCode (t : SortTy) (C : Br) : Sketch :=
  let s := SortTy.set t
  let j := s.level
  let x := E.p j (bound C)
  let D := outer t C
  let y := E.p j (bound D)
  let rawY := E.arr (.guard s (.slot 0)) (core t (.slot 1) (.slot 0))
  let rawX := E.arr (.guard s (.slot 0)) (.all j rawY)
  let yy := E.arr (.guard s (.slot 0)) (core t x (.slot 0))
  .fresh j rawX (bound C) (impF' (.guard s x) (.all j yy)
    (.fresh j yy (bound D) (impF' (.guard s y) (core t x y)
      (impF' (diagonal t x y) (.equality s x y) (.hole (single t C))))))

theorem exactCode (ν : Names) (t : SortTy) (C : Br) :
    extPlan ν t C = extCode t C := by
  unfold extPlan extCode
  dsimp only
  rw [formCore]
  rw [shiftSecond (t := t) (x := .p (.set t : SortTy).level (bound C)) trivial] <;> rfl

theorem exterior {k : Nat} (ν : Names) (t : SortTy) (C : Br)
    (fits : (.set t : SortTy).level < k)
    (source : neg (form ν (extFormula t)) ∈ C) :
    Shape k k C (extPlan ν t C) [single t C] := by
  let s := SortTy.set t
  let j := s.level
  let x := E.p j (bound C)
  let D := outer t C
  let y := E.p j (bound D)
  let Gx := E.guard s x
  let Gy := E.guard s y
  let E0 := E.equality s x y
  let Di := diagonal t x y
  let rawY := E.arr (.guard s (.slot 0)) (core t (.slot 1) (.slot 0))
  let rawX := E.arr (.guard s (.slot 0)) (.all j rawY)
  let yy := E.arr (.guard s (.slot 0)) (core t x (.slot 0))
  let a := bound C
  let b := bound D
  let q := single t C
  have src : neg (.all j rawX) ∈ C := by
    rw [sourceFormula] at source
    exact source
  have g : Shape k k q.roof (.hole q) [q] := .hole q fits
  have imp3 : Shape k k (inner t C) (impF' Di E0 (.hole q)) [q] :=
    negImpShape (List.Mem.head _) g
  have imp2 : Shape k k (neg (.arr Gy (core t x y))::D)
      (impF' Gy (core t x y) (impF' Di E0 (.hole q))) [q] :=
    negImpShape (List.Mem.head _) imp3
  have innerOpen : E.plug y 0 yy = E.arr Gy (core t x y) :=
    openInner t x y trivial trivial
  have innerFresh : Shape k k D
      (.fresh j yy b (impF' Gy (core t x y) (impF' Di E0 (.hole q)))) [q] := by
    apply Shape.fresh _ _ _ (List.Mem.head _) (Nat.le_refl _)
    change Shape k k (neg (E.plug y 0 yy)::D) _ _
    rw [innerOpen]
    exact imp2
  have innerImp : Shape k k (neg (.arr Gx (.all j yy))::C)
      (impF' Gx (.all j yy)
        (.fresh j yy b (impF' Gy (core t x y) (impF' Di E0 (.hole q))))) [q] :=
    negImpShape (List.Mem.head _) innerFresh
  have outerOpen : E.plug x 0 rawX = E.arr Gx (.all j yy) := openOuter t x trivial
  rw [exactCode]
  apply Shape.fresh _ _ _ src (Nat.le_refl _)
  change Shape k k (neg (E.plug x 0 rawX)::C) _ _
  rw [outerOpen]
  exact innerImp

theorem exactRoster {k : Nat} (ν : Names) (t : SortTy) (C : Br)
    (fits : (.set t : SortTy).level < k)
    (source : neg (form ν (extFormula t)) ∈ C) :
    StockTermRelationBuckets.collect k C (extPlan ν t C) = some [single t C] :=
  StockBucketRosterProof.collectOfRoster (shapeRoster (exterior ν t C fits source))

end StockExtExteriorShape
