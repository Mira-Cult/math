import SourceProofTransport.Source.StockHigherSetPropCases
import SourceProofTransport.Source.StockHigherSetScopeEnter
import SourceProofTransport.Source.StockNatCovBinders
import SourceProofTransport.Source.StockDiagonalOpenIff
import SourceProofTransport.Source.StockShapeWell

/-! Actual eigen cases of the changed-set covariance planner. The inherited
roster is transported across the real ordered aperture; the new binder is
introduced by its actual guard cell, never a default name/index. -/
namespace StockHigherSetQuantCases
open Z3Source RichGentzen RichGentzen.Signed
open StockGroundTarget StockGroundSource StockFiniteFormulaType
open StockSetMatrixCov StockHigherSetScopeEnter StockHigherSetPropCases
open StockHigherSetFrameBasis StockHigherSetEqAtom StockBucketOrderedFill
open StockSealedRelationTermSelf (Sketch atPort impF' impT')
open StockPALeavesSymbolicThree (rightF leftT)
open StockPALeavesSymbolicSix (rightT)
open StockNatCovBinders (openedArr openedConj pushEq)

theorem matrixL {k c C H} (G : Good k c C H) (s : SortTy) (n : Nat)
    (D : Br) (i : Nat) (f : Fm) :
    E.plug (.p s.level n) 0 (form (RichGentzen.enter H.namesL s) f) =
      form (H.enter s (.p s.level n) D i).namesL f := by
  rw [enterL,pushEq]
  exact formOpen H.namesL G.closedL s (.p s.level n) trivial f

theorem matrixR {k c C H} (G : Good k c C H) (s : SortTy) (n : Nat)
    (D : Br) (i : Nat) (f : Fm) :
    E.plug (.p s.level n) 0 (form (RichGentzen.enter H.namesR s) f) =
      form (H.enter s (.p s.level n) D i).namesR f := by
  rw [enterR,pushEq]
  exact formOpen H.namesR G.closedR s (.p s.level n) trivial f

theorem identity {k : Nat} {C : Br} {a : E} (ty : OK k [] a .fm)
    (p : pos a ∈ C) (n : neg a ∈ C) :
    Shape k k C (.ready (StockCanonicalSpec.identity a C)) [] :=
  .ready _ (StockCanonicalSpec.identity_check ty p n)

theorem impFShape {k : Nat} {C : Br} {a b : E} {p : Sketch} {rs}
    (port : neg (.arr a b) ∈ C) (child : Shape k k (rightF a b C) p rs) :
    Shape k k C (impF' a b p) rs :=
  .notF _ port (.andT _ _ (List.Mem.head _) (.notT _ (List.Mem.tail _ (List.Mem.head _)) child))

theorem exactAll {k : Nat} {s : SortTy} {f : Fm} (ih : Hyp k f) : Hyp k (.all s f) := by
  intro c C H i j G wf input
  obtain ⟨allow,body⟩ := Bool.and_eq_true_iff.mp wf
  have fit : s.level < k := G.width ▸ (of_decide_eq_true allow : s.level < c.length)
  let left := form (RichGentzen.enter H.namesL s) f
  let right := form (RichGentzen.enter H.namesR s) f
  let G0 := E.guard s (.slot 0)
  let a := bound C
  let w := E.p s.level a
  let g := E.guard s w
  let l := E.plug w 0 left
  let r := E.plug w 0 right
  let F := rightF g r (neg (.arr g r)::C)
  let D := pos (.arr g l)::F
  let E' := rightT g l D
  let P := [pos l,neg (.neg l),neg (.conj g (.neg l)),pos (.arr g l),
    neg r,pos g,pos (.neg r),pos (.conj g (.neg r)),neg (.arr g r)]
  let N := H.enter s w E' 5
  let gg : Sketch := .ready (StockCanonicalSpec.identity g (leftT g l D))
  have ow : OK k [] w (.obj s.level) := .p fit
  have gTy := guard G.minimum fit ow
  have base : Good k c E' H := G.prefix P
  have G' : Good k (c.push s) E' N := StockHigherSetScopeEnter.Good.enter base s w 5 ow (by change 5 < (P++C).length; simp [P]) rfl
  have el : l = form N.namesL f := matrixL G s a E' 5 f
  have er : r = form N.namesR f := matrixR G s a E' 5 f
  have slots : Slots N f E' 0 4 := by
    constructor
    · change some (pos l) = some (pos (form N.namesL f))
      rw [el]
    · change some (neg r) = some (neg (form N.namesR f))
      rw [er]
  obtain ⟨p,rs,run,tree,join⟩ := ih G' body slots
  refine ⟨.fresh s.level (.arr G0 right) a (withImpF g r
    (.allT s.level (.arr G0 left) w (withImpT g l gg p))),rs,?_,?_,join⟩
  · unfold prepare
    change (if !(atPort C i (plus H (.all s f)) && atPort C j (minus H (.all s f))) then none else
      (prepare N f E' 0 4).bind _) = _
    rw [hits input]
    change (prepare N f E' 0 4).bind _ = _
    rw [run]
    rfl
  · have yes : pos g ∈ leftT g l D :=
      .tail _ (.tail _ (.tail _ (.tail _ (List.Mem.head _))))
    have q : Shape k k (leftT g l D) gg [] := identity gTy yes (List.Mem.head _)
    have imp : Shape k k D (withImpT g l gg p) rs := StockDiagonalOpenIff.impTShape (List.Mem.head _) q tree
    have mounted : Shape k k (pos (E.plug w 0 (.arr G0 left))::F) (withImpT g l gg p) rs := by
      change Shape k k (pos (E.plug w 0 (.arr (.guard s (.slot 0)) left))::F) _ _
      rw [openedArr s w left (show ClosedAt 0 w from trivial)]
      exact imp
    have old : pos (.all s.level (.arr G0 left)) ∈ F :=
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (exposedPositive input)))))
    have all := Shape.allT s.level (.arr G0 left) w old ow mounted
    have f : Shape k k (neg (.arr g r)::C)
        (withImpF g r (.allT s.level (.arr G0 left) w (withImpT g l gg p))) rs :=
      impFShape (List.Mem.head _) all
    apply Shape.fresh s.level (.arr G0 right) a (exposedNegative input) (Nat.le_refl _)
    change Shape k k (neg (E.plug w 0 (.arr (.guard s (.slot 0)) right))::C) _ _
    rw [openedArr s w right (show ClosedAt 0 w from trivial)]
    exact f

theorem exactEx {k : Nat} {s : SortTy} {f : Fm} (ih : Hyp k f) : Hyp k (.ex s f) := by
  intro c C H i j G wf input
  obtain ⟨allow,body⟩ := Bool.and_eq_true_iff.mp wf
  have fit : s.level < k := G.width ▸ (of_decide_eq_true allow : s.level < c.length)
  let left := form (RichGentzen.enter H.namesL s) f
  let right := form (RichGentzen.enter H.namesR s) f
  let G0 := E.guard s (.slot 0)
  let aL := E.conj G0 left
  let aR := E.conj G0 right
  let uL := E.all s.level (.neg aL)
  let uR := E.all s.level (.neg aR)
  let a := bound (neg uL::C)
  let w := E.p s.level a
  let g := E.guard s w
  let l := E.plug w 0 left
  let r := E.plug w 0 right
  let F := [pos g,pos l,pos (.conj g l),neg (.neg (.conj g l)),neg uL]++C
  let D := [neg (.conj g r),pos (.neg (.conj g r)),pos uR]++F
  let E' := neg r::D
  let P := [neg r,neg (.conj g r),pos (.neg (.conj g r)),pos uR,
    pos g,pos l,pos (.conj g l),neg (.neg (.conj g l)),neg uL]
  let N := H.enter s w E' 4
  let gg : Sketch := .ready (StockCanonicalSpec.identity g (neg g::D))
  have ow : OK k [] w (.obj s.level) := .p fit
  have gTy := guard G.minimum fit ow
  have base : Good k c E' H := G.prefix P
  have G' : Good k (c.push s) E' N := StockHigherSetScopeEnter.Good.enter base s w 4 ow (by change 4 < (P++C).length; simp [P]) rfl
  have el : l = form N.namesL f := matrixL G s a E' 4 f
  have er : r = form N.namesR f := matrixR G s a E' 4 f
  have slots : Slots N f E' 5 0 := by
    constructor
    · change some (pos l) = some (pos (form N.namesL f))
      rw [el]
    · change some (neg r) = some (neg (form N.namesR f))
      rw [er]
  obtain ⟨p,rs,run,tree,join⟩ := ih G' body slots
  refine ⟨.notT uL (.fresh s.level (.neg aL) a (.notF (.conj g l)
    (.andT g l (.notF uR (.allT s.level (.neg aR) w (.notT (.conj g r) (.andF g r gg p))))))),
    rs,?_,?_,join⟩
  · unfold prepare
    change (if !(atPort C i (plus H (.ex s f)) && atPort C j (minus H (.ex s f))) then none else
      (prepare N f E' 5 0).bind _) = _
    rw [hits input]
    change (prepare N f E' 5 0).bind _ = _
    rw [run]
    rfl
  · have yes : pos g ∈ neg g::D :=
      .tail _ (.tail _ (.tail _ (.tail _ (List.Mem.head _))))
    have q : Shape k k (neg g::D) gg [] := identity gTy yes (List.Mem.head _)
    have pair : Shape k k D (.andF g r gg p) rs := .andF g r (List.Mem.head _) q tree
    have tail := Shape.notT (.conj g r) (List.Mem.head (pos uR::F)) pair
    have mount : Shape k k (pos (E.plug w 0 (.neg aR))::pos uR::F)
        (.notT (.conj g r) (.andF g r gg p)) rs := by
      rw [show E.plug w 0 (.neg aR) = .neg (.conj g r) from
        openedConj s w right (show ClosedAt 0 w from trivial)]
      exact tail
    have all := Shape.allT s.level (.neg aR) w (List.Mem.head F) ow mount
    have old : neg (.neg uR) ∈ F :=
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (exposedNegative input)))))
    have rightPort := Shape.notF uR old all
    have andPort := Shape.andT g l (List.Mem.head (neg (.neg (.conj g l))::neg uL::C)) rightPort
    have leftPort := Shape.notF (.conj g l) (List.Mem.head (neg uL::C)) andPort
    apply Shape.notT uL (exposedPositive input)
    apply Shape.fresh s.level (.neg aL) a (List.Mem.head _) (Nat.le_refl _)
    rw [show E.plug w 0 (.neg aL) = .neg (.conj g l) from
      openedConj s w left (show ClosedAt 0 w from trivial)]
    exact leftPort

end StockHigherSetQuantCases
