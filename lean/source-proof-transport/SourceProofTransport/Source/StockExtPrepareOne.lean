import SourceProofTransport.Source.StockBucketTheoryKits
import SourceProofTransport.Source.StockGroundTarget
import SourceProofTransport.Source.StockBucketRosterProof

/-! The exact structural Ext shell yields one inherited diagonal request
at its canonical typed lower shelf. This checks source/target naming and
roster shape; it does not assume or synthesize a completed Ext output. -/
namespace StockExtPrepareOne
open Z3Source RichGentzen RichGentzen.Signed
open StockGroundTarget
open StockSealedRelationTermSelf (diagonal Desc Mode Request Sketch)
open StockPALeavesSymbolicThree (rightF)
open StockBucketTheoryKits (extCore extPlan)

def core (t : SortTy) (x y : E) : E :=
  .arr (diagonal t x y) (.equality (.set t) x y)

def quant (t : SortTy) (body : E) : E :=
  .all t.level (.arr (.guard t (.slot 0)) body)

theorem mapDiag (M : SlotAction) (t : SortTy) (d : Nat) (x y : E) :
    M.act d (diagonal t x y) = diagonal t (M.act d x) (M.act d y) := by
  simp only [diagonal,M.all,E.arr,E.iff,M.neg,M.conj,M.ap,mapGuard,M.cross,slotZero]

theorem mapCore (M : SlotAction) (t : SortTy) (d : Nat) (x y : E) :
    M.act d (core t x y) = core t (M.act d x) (M.act d y) := by
  simp only [core,E.arr,M.neg,M.conj,mapDiag,mapEquality]

theorem formCore (ν : Names) (t : SortTy) :
    form (enter (enter ν (.set t)) (.set t)) (extCore t) = core t (.slot 1) (.slot 0) := by
  cases t with
  | nat => rfl
  | set t =>
    have ne : (.set (.set t) : SortTy) ≠ .set t := by
      intro h
      have e := congrArg SortTy.level h
      simp [SortTy.level] at e
    simp [extCore,core,diagonal,form,Tm.var0,Fm.iff,obj,enter,E.up,ne,E.iff]

theorem sourceFormula (ν : Names) (t : SortTy) :
    form ν (extFormula t) = quant (.set t) (quant (.set t) (core t (.slot 1) (.slot 0))) := by
  change quant (.set t) (quant (.set t) (form (enter (enter ν (.set t)) (.set t)) (extCore t))) = _
  rw [formCore]

theorem mapQuant (M : SlotAction) (t : SortTy) (d : Nat) (body : E) :
    M.act d (quant t body) = quant t (M.act (d+1) body) := by
  simp only [quant,M.all,E.arr,M.neg,M.conj,mapGuard,slotZero]

theorem openOuter (t : SortTy) (x : E) (hx : ClosedAt 0 x) :
    E.plug x 0 (E.arr (.guard (.set t) (.slot 0))
      (quant (.set t) (core t (.slot 1) (.slot 0)))) =
      E.arr (.guard (.set t) x) (quant (.set t) (core t x (.slot 0))) := by
  let M := plugAction x hx
  change M.act 0 (E.arr (.guard (.set t) (.slot 0)) (quant (.set t) (core t (.slot 1) (.slot 0)))) = _
  have one : M.act 1 (.slot 1) = x := rfl
  have zero : M.act 0 (.slot 0) = x := rfl
  simp only [E.arr,M.neg,M.conj,mapGuard,mapQuant,mapCore,one,zero,slotZero]

theorem openInner (t : SortTy) (x y : E) (hx : ClosedAt 0 x) (hy : ClosedAt 0 y) :
    E.plug y 0 (E.arr (.guard (.set t) (.slot 0)) (core t x (.slot 0))) =
      E.arr (.guard (.set t) y) (core t x y) := by
  let M := plugAction y hy
  change M.act 0 (E.arr (.guard (.set t) (.slot 0)) (core t x (.slot 0))) = _
  have zero : M.act 0 (.slot 0) = y := rfl
  have same : M.act 0 x = x := closedPlug hx y
  simp only [E.arr,M.neg,M.conj,mapGuard,mapCore,zero,same]

def outer (t : SortTy) (C : Br) : Br :=
  let x := E.p (.set t : SortTy).level (bound C)
  let g := E.guard (.set t) x
  let v := quant (.set t) (core t x (.slot 0))
  rightF g v (neg (.arr g v) :: C)

def inner (t : SortTy) (C : Br) : Br :=
  let D := outer t C
  let x := E.p (.set t : SortTy).level (bound C)
  let y := E.p (.set t : SortTy).level (bound D)
  let g := E.guard (.set t) y
  let b := core t x y
  rightF g b (neg (.arr g b) :: D)

def single (t : SortTy) (C : Br) : Request :=
  let D := outer t C
  let x := E.p (.set t : SortTy).level (bound C)
  let y := E.p (.set t : SortTy).level (bound D)
  ⟨.set t,.relation,.diagonal x y 10 1,
    rightF (diagonal t x y) (.equality (.set t) x y) (inner t C),0⟩

theorem headRows (t : SortTy) (C : Br) :
    let r := single t C
    let x := E.p (.set t : SortTy).level (bound C)
    let y := E.p (.set t : SortTy).level (bound (outer t C))
    r.roof[0]? = some (neg (.equality (.set t) x y)) ∧
    r.roof[1]? = some (pos (diagonal t x y)) ∧
    r.roof[10]? = some (pos (E.guard (.set t) x)) :=
  ⟨rfl,rfl,rfl⟩

end StockExtPrepareOne
