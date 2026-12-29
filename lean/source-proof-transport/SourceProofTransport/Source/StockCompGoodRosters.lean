import SourceProofTransport.Source.StockCompSourceEntrance
import SourceProofTransport.Source.StockDiagonalOpeningPoint

/-! Exact preliminary Good branches for the single canonical W.
No directional answer/Good formula is assumed in the source envelope. -/
namespace StockCompGoodRosters
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget StockShapeWell
open StockTheoryLeafEnvelope (Request nominal)
open StockCompSourceEntrance StockFiniteFormulaType
open StockCompGroundPlug (packRoof)
open StockSealedRelationTermSelf (relBody)
open StockPALeavesSymbolicThree (rightF)
open StockTesterGoodCore (Above more chain)
open StockTesterGoodGuards (rightFAbove)

def goodRoof (r : Request) (t : SortTy) (a : Fm) : Br := neg (gd r t a)::roof r t a
def b0 (r : Request) (t : SortTy) (a : Fm) := relBody t (w r t a) (w r t a)
def x (r : Request) (t : SortTy) (a : Fm) := E.p t.level (bound (goodRoof r t a))
def b1 (r : Request) (t : SortTy) (a : Fm) := E.plug (x r t a) 1 (b0 r t a)
def F0 (r : Request) (t : SortTy) (a : Fm) : Br :=
  neg (.all t.level (b1 r t a))::goodRoof r t a
def y (r : Request) (t : SortTy) (a : Fm) := E.p t.level (bound (F0 r t a))
def mX (r : Request) (t : SortTy) (a : Fm) := E.ap (w r t a) (x r t a)
def mY (r : Request) (t : SortTy) (a : Fm) := E.ap (w r t a) (y r t a)
def cross (r : Request) (t : SortTy) (a : Fm) := E.equality t (x r t a) (y r t a)
def fst (r : Request) (t : SortTy) (a : Fm) := E.arr (mX r t a) (mY r t a)
def snd (r : Request) (t : SortTy) (a : Fm) := E.arr (mY r t a) (mX r t a)
def pair (r : Request) (t : SortTy) (a : Fm) := E.conj (fst r t a) (snd r t a)
def bare (r : Request) (t : SortTy) (a : Fm) := E.arr (cross r t a) (pair r t a)
def F (r : Request) (t : SortTy) (a : Fm) : Br :=
  rightF (cross r t a) (pair r t a) (neg (bare r t a)::F0 r t a)
def C (r : Request) (t : SortTy) (a : Fm) (rev : Bool) : Br :=
  if rev then rightF (mY r t a) (mX r t a) (neg (snd r t a)::F r t a)
  else rightF (mX r t a) (mY r t a) (neg (fst r t a)::F r t a)
def l (r : Request) (t : SortTy) (a : Fm) (rev : Bool) := if rev then y r t a else x r t a
def u (r : Request) (t : SortTy) (a : Fm) (rev : Bool) := if rev then x r t a else y r t a
def bodyX (r : Request) (t : SortTy) (a : Fm) (rev : Bool) := E.plug (l r t a rev) 0 (matrix r t a)
def bodyY (r : Request) (t : SortTy) (a : Fm) (rev : Bool) := E.plug (u r t a rev) 0 (matrix r t a)
def D (r : Request) (t : SortTy) (a : Fm) (rev : Bool) : Br :=
  [neg (.conj (.guard t (u r t a rev)) (bodyY r t a rev)),
   pos (.guard t (l r t a rev)),pos (bodyX r t a rev),
   pos (.conj (.guard t (l r t a rev)) (bodyX r t a rev))] ++ C r t a rev
def Lo (r : Request) (t : SortTy) (a : Fm) (rev : Bool) := neg (.guard t (u r t a rev))::D r t a rev
def Hi (r : Request) (t : SortTy) (a : Fm) (rev : Bool) := neg (bodyY r t a rev)::D r t a rev

theorem exactPorts (r : Request) (t : SortTy) (a : Fm) (v : Bool) :
    (C r t a v)[6]? = some (pos (cross r t a)) ∧
    (Lo r t a v)[11]? = some (pos (cross r t a)) ∧
    (Hi r t a v)[11]? = some (pos (cross r t a)) ∧
    (Hi r t a v)[3]? = some (pos (bodyX r t a v)) ∧
    (Hi r t a v)[0]? = some (neg (bodyY r t a v)) := by
  cases v <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem inherited (r : Request) (t : SortTy) (a : Fm) (v : Bool) :
    Above r.target (Hi r t a v) := by
  let B := sh r t a
  let W := w r t a
  have A0 : Above r.target (goodRoof r t a) :=
    more _ [neg (gd r t a),neg (E.plug W 0 B),pos (E.plug W 0 (.neg B)),pos (.all (t.level+1) (.neg B))]
  have A1 : Above (goodRoof r t a) (F0 r t a) := more _ [neg (.all t.level (b1 r t a))]
  have A2 : Above (F0 r t a) (F r t a) := chain (more _ [neg (bare r t a)]) (rightFAbove _ _ _)
  have A3 : Above (F r t a) (C r t a v) := by
    cases v
    · exact chain (more _ [neg (fst r t a)]) (rightFAbove _ _ _)
    · exact chain (more _ [neg (snd r t a)]) (rightFAbove _ _ _)
  have A4 : Above (C r t a v) (Hi r t a v) := more _
    [neg (bodyY r t a v),neg (.conj (.guard t (u r t a v)) (bodyY r t a v)),
     pos (.guard t (l r t a v)),pos (bodyX r t a v),pos (.conj (.guard t (l r t a v)) (bodyX r t a v))]
  exact chain A0 (chain A1 (chain A2 (chain A3 A4)))

theorem openR (r : Request) (t : SortTy) (a : Fm) (h : Original r t a) :
    E.plug (y r t a) 0 (b1 r t a) = bare r t a := by
  have hw := closedOfOK (materialOperands h).2.2
  exact StockDiagonalOpeningPoint.openPair hw hw trivial trivial

theorem rightCapture {k : Nat} {a b : E} {C : Br}
    (W : typed k C) (A : OK k [] a .fm) (B : OK k [] b .fm) :
    typed k (rightF a b C) :=
  consNeg (consPos (consPos (consPos W (.conj A (.neg B))) (.neg B)) A) B

theorem negInner {k : Nat} {slots : List Nat} {a : E}
    (h : OK k slots (.neg a) .fm) : OK k slots a .fm := by
  cases h with | neg h => exact h

theorem allInner {k s : Nat} {slots : List Nat} {a : E}
    (h : OK k slots (.all s a) .fm) : OK k (s::slots) a .fm := by
  cases h with | all _ h => exact h

theorem rootTyped {r : Request} {t : SortTy} {a : Fm} (h : Original r t a) :
    typed r.context.length (goodRoof r t a) := by
  let k := r.context.length
  have W := well_iff.mp h.wellRoof
  obtain ⟨p,_,_,_,_,face,G⟩ := h.ports.last
  have θ0 : neg (form (nominal r.scope) (compFormula t a)) ∈ r.target :=
    List.mem_iff_getElem?.mpr ⟨p.index,G.trans (congrArg some face)⟩
  rw [(shaped h).1] at θ0
  have θ : OK k [] (E.ex (t.level+1) (sh r t a)) .fm := W _ θ0
  let U := E.all (t.level+1) (.neg (sh r t a))
  have Uok : OK k [] U .fm := negInner θ
  obtain ⟨_,_,Wok⟩ := materialOperands h
  have opened := plugGround (negInner (allInner Uok)) Wok
  have wc := plugGround (allInner Uok) Wok
  have gdOk : OK k [] (gd r t a) .fm := by
    rw [(shaped h).2] at opened
    cases opened with | conj l _ => exact l
  exact consNeg (consNeg (consPos (consPos W Uok) wc) opened) gdOk

theorem scopes {r : Request} {t : SortTy} {a : Fm} (h : Original r t a) (v : Bool) :
    let k := r.context.length
    OK k [] (x r t a) (.obj t.level) ∧ OK k [] (y r t a) (.obj t.level) ∧
    well k (Lo r t a v) = true ∧ well k (Hi r t a v) = true := by
  let k := r.context.length
  have min : 1 < k := by have z := h.level; change t.level+1 < k at z; omega
  have fit : t.level < k := Nat.lt_of_succ_lt h.level
  have ax : OK k [] (x r t a) (.obj t.level) := .p fit
  have ay : OK k [] (y r t a) (.obj t.level) := .p fit
  obtain ⟨_,m,w⟩ := materialOperands h
  have firstAll : OK k [] (.all t.level (.all t.level (b0 r t a))) .fm :=
    (rootTyped h) _ (List.Mem.head _)
  have nextAll : OK k [] (.all t.level (b1 r t a)) .fm := plugGround (allInner firstAll) ax
  have stem := consNeg (rootTyped h) nextAll
  have eq := relation min t fit ax ay
  have L : OK k [] (mX r t a) .fm := .ap w ax
  have R : OK k [] (mY r t a) .fm := .ap w ay
  have f := arr L R
  have g := arr R L
  have both := OK.conj f g
  have start : typed k (F r t a) := rightCapture (consNeg stem (arr eq both)) eq both
  have Cok : typed k (C r t a v) := by
    cases v
    · exact rightCapture (consNeg start f) L R
    · exact rightCapture (consNeg start g) R L
  have lty : OK k [] (l r t a v) (.obj t.level) := by cases v <;> assumption
  have uty : OK k [] (u r t a v) (.obj t.level) := by cases v <;> assumption
  have gl := guard min fit lty
  have gu := guard min fit uty
  have lx := plugGround m lty
  have ux := plugGround m uty
  have D' := consNeg (consPos (consPos (consPos Cok (.conj gl lx)) lx) gl) (.conj gu ux)
  exact ⟨ax,ay,well_iff.mpr (consNeg D' gu),well_iff.mpr (consNeg D' ux)⟩

end StockCompGoodRosters
