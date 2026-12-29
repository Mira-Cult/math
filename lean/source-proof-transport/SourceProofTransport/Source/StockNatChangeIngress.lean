import SourceProofTransport.Source.StockIndInitialGood
import SourceProofTransport.Source.StockNatEqSubstGeneric

/-! Ordered ingress after exactly two AndT operations on the positive
guarded original Nat equality. Shared by a Nat Comp direction and Nat EqSubst. -/
namespace StockNatChangeIngress
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockNatMatrixCov StockNatCovFrame
open StockNatCovGuardFrame StockNatCovNumFrame StockGroundTarget
open StockIndOriginalGuardTable StockIndInitialNumbers StockLocalNumberCheck

structure Gate (r : Request) (x y : E) (C : Br) (P : Br) : Prop where
  table : Table r
  minimum : 1 < r.context.length
  inherited : C = P ++ r.target
  left : OK r.context.length [] x (.obj 0)
  right : OK r.context.length [] y (.obj 0)
  atRight : C[0]? = some (pos (.number y))
  atEq : C[1]? = some (pos (.eq x y))
  atLeft : C[2]? = some (pos (.number x))

def shifted (r : Request) : List GuardCell :=
  (old r).map (fun g => if g.sort = SortTy.nat then {g with index := g.index+1} else g)

def moved (r : Request) (x y : E) (C : Br) (oldCells : List Cell) : Frame :=
  let v := nominal r.scope
  ⟨StockNominalShells.push v .nat x,StockNominalShells.push v .nat y,
    ⟨selfBasis x (C.length-2),selfBasis y C.length,.hyp x y⟩::oldCells,shifted r⟩

theorem legacyGate {r : Request} {x y : E} {C P : Br} (G : Gate r x y C P) :
    ∃ cells, (List.range (r.context.depth .nat)).mapM (recipe r) = some cells ∧
      StockNatEqSubstGeneric.frame r x y C P.length = some (moved r x y C cells) ∧
      Good r.context.length (r.context.push .nat) C (moved r x y C cells) := by
  let v := nominal r.scope
  let k := r.context.length
  have allow : r.context.allows .nat = true := by
    have fit := G.minimum
    exact decide_eq_true (by change 0 < r.context.length; omega)
  obtain ⟨cells,run,each⟩ := allNat G.table allow
  let H := moved r x y C cells
  have keep : C.drop P.length = r.target := by rw [G.inherited,List.drop_left]
  have gate : ¬ (C.drop P.length ≠ r.target ∨ ¬ atPort C 0 (pos (.number y)) ∨
      ¬ atPort C 1 (pos (.eq x y)) ∨ ¬ atPort C 2 (pos (.number x))) := by
    simp [keep,atPort,G.atRight,G.atEq,G.atLeft]
  have made : StockNatEqSubstGeneric.frame r x y C P.length = some H := by
    unfold StockNatEqSubstGeneric.frame
    change (if C.drop P.length ≠ r.target ∨ ¬ atPort C 0 (pos (.number y)) ∨
      ¬ atPort C 1 (pos (.eq x y)) ∨ ¬ atPort C 2 (pos (.number x))
      then none else ((List.range (r.context.depth .nat)).mapM (recipe r)).bind (fun xs => some (moved r x y C xs))) = _
    rw [ite_eq_right gate,run]
    rfl
  have n2 : 2 < C.length := (List.getElem?_eq_some_iff.mp G.atLeft).choose
  have a0 := selfOkay G.left n2 G.atLeft
  have b0 := selfOkay G.right ((List.getElem?_eq_some_iff.mp G.atRight).choose) G.atRight
  have current : (Line.hyp x y).check k C = true := by
    change decide (pos (.eq x y) ∈ C) = true
    exact decide_eq_true (List.mem_iff_getElem?.mpr ⟨1,G.atEq⟩)
  have ns : NumFrame k C H ((r.context.push .nat).depth .nat) := by
    rw [Z3Source.OpenWf.depth allow]
    simp only [Z3Source.under,↓reduceIte]
    intro j hj
    cases j with
    | zero => exact ⟨_,rfl,a0,b0,rfl,rfl,current,rfl⟩
    | succ i =>
      obtain ⟨b,B,e⟩ := each i (by omega)
      have A := e.l.later P
      have Q := e.r'.later P
      have D := lineMono b.across (fun _ h => List.mem_append_right P h) e.across
      rw [← G.inherited] at A Q D
      exact ⟨b,B,A,Q,e.left,e.right,D,e.oriented⟩
  have support := StockSourceRoofWell.frame r.context v (StockKnownNumberTotal.nominalGround r.scope)
  have ground := StockIndPrepareTotal.groundNominal r
  have stationary : ∀ {s : SortTy}, s ≠ .nat → ∀ i, H.namesL s i = H.namesR s i := by
    intro s ne i
    change StockNominalShells.push v .nat x s i = StockNominalShells.push v .nat y s i
    rw [StockNominalShells.pushOther _ _ _ _ _ ne,StockNominalShells.pushOther _ _ _ _ _ ne]
  refine ⟨cells,run,made,⟨G.minimum,Ctx.push_length _ _,pushFit support G.left,pushFit support G.right,
    pushClosed ground (closedOfOK G.left),pushClosed ground (closedOfOK G.right),stationary,?_,ns⟩⟩
  intro s i ne S0 Si
  rw [Ctx.allows_push] at S0
  rw [Z3Source.OpenWf.depth S0] at Si
  have b : i < r.context.depth s := by simpa [Z3Source.under,ne] using Si
  obtain ⟨u,U,ts,is⟩ := oldFound G.table s i S0 b
  have A := allOld G.table U
  have named : u.tag = H.namesL s i := by
    change u.tag = StockNominalShells.push v .nat x s i
    rw [A.tag,ts,is,StockNominalShells.pushOther _ _ _ _ _ ne]
  have notNat : u.sort ≠ .nat := fun e => ne (ts.symm.trans e)
  have oldMem : u ∈ H.guards := List.mem_map.mpr ⟨u,U,ite_eq_right notNat⟩
  have rightRow : C[C.length-u.fromTail]? = some (pos (.guard s (H.namesL s i))) := by
    rw [G.inherited,indexCarry P r.target A.upper,← named,← ts]
    exact A.face
  have width : u.fromTail ≤ C.length := by
    rw [G.inherited,List.length_append]; have e := A.upper; omega
  exact ⟨u,oldMem,ts,is,named,A.lower,width,rightRow⟩

end StockNatChangeIngress
