import SourceProofTransport.Source.StockNatCovGeometry

/-! Both exact eigen contours for symbolic authored Nat covariance.
Fresh guards are created in their actual ordered branch and only the
fresh nominal is opened in both original source name maps. -/
namespace StockNatCovBinders
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget StockGroundSource
open StockNatMatrixCov StockNatCovGeometry
open StockPALeavesSymbolicThree (rightF leftT)
open StockPALeavesSymbolicSix (rightT)

theorem openedGuard (s : SortTy) (w : E) (closed : ClosedAt 0 w) :
    E.plug w 0 (.guard s (.slot 0)) = .guard s w := by
  let M := plugAction w closed
  change M.act 0 (.guard s (.slot 0)) = _
  rw [mapGuard]
  rfl

theorem openedArr (s : SortTy) (w a : E) (closed : ClosedAt 0 w) :
    E.plug w 0 (.arr (.guard s (.slot 0)) a) = .arr (.guard s w) (E.plug w 0 a) := by
  change E.neg (.conj (E.plug w 0 (.guard s (.slot 0))) (.neg (E.plug w 0 a))) = _
  rw [openedGuard s w closed]
  rfl

theorem openedConj (s : SortTy) (w a : E) (closed : ClosedAt 0 w) :
    E.plug w 0 (.neg (.conj (.guard s (.slot 0)) a)) =
      .neg (.conj (.guard s w) (E.plug w 0 a)) := by
  change E.neg (.conj (E.plug w 0 (.guard s (.slot 0))) (E.plug w 0 a)) = _
  rw [openedGuard s w closed]

def allCut (s : SortTy) (left right : E) (C : Br) : Br :=
  let w := E.p s.level (bound C)
  let g := E.guard s w
  let l := E.plug w 0 left
  let r := E.plug w 0 right
  let F := rightF g r (neg (.arr g r)::C)
  let D := pos (.arr g l)::F
  rightT g l D

theorem allShape {k : Nat} {s : SortTy} {left right : E} {C : Br} {p : Plan}
    (fit : s.level < k)
    (hp : pos (.all s.level (.arr (.guard s (.slot 0)) left)) ∈ C)
    (hn : neg (.all s.level (.arr (.guard s (.slot 0)) right)) ∈ C)
    (hg : OK k [] (.guard s (.p s.level (bound C))) .fm)
    (child : Valid k (allCut s left right C) p) :
    let a := bound C
    let w := E.p s.level a
    let g := E.guard s w
    let l := E.plug w 0 left
    let r := E.plug w 0 right
    let G0 := E.guard s (.slot 0)
    let D := pos (.arr g l)::rightF g r (neg (.arr g r)::C)
    Valid k C (StockNatMatrixCov.fresh s.level (.arr G0 right) a
      (withImpF g r (StockNatMatrixCov.allT s.level (.arr G0 left) w
        (withImpT g l (ready (StockCanonicalSpec.identity g (leftT g l D))) p)))) := by
  let a := bound C
  let w := E.p s.level a
  let g := E.guard s w
  let l := E.plug w 0 left
  let r := E.plug w 0 right
  let F := rightF g r (neg (.arr g r)::C)
  let D := pos (.arr g l)::F
  let Q := ready (StockCanonicalSpec.identity g (leftT g l D))
  have yes : pos g ∈ leftT g l D :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have ckQ : Valid k (leftT g l D) Q := identity hg yes (List.Mem.head _)
  have ckImp : Valid k D (withImpT g l Q p) :=
    impT (List.Mem.head _) ckQ child
  have old : pos (.all s.level (.arr (.guard s (.slot 0)) left)) ∈ F :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hp))))
  have H : Valid k (pos (E.plug w 0 (.arr (.guard s (.slot 0)) left))::F) (withImpT g l Q p) := by
    rw [openedArr s w left (show ClosedAt 0 w from trivial)]
    exact ckImp
  have ckAll := allT old (.p fit) H
  have ckF := impF (List.Mem.head _) ckAll
  apply fresh hn (Nat.le_refl _)
  rw [openedArr s w right (show ClosedAt 0 w from trivial)]
  exact ckF

def exCut (s : SortTy) (left right : E) (C : Br) : Br :=
  let G0 := E.guard s (.slot 0)
  let uL := E.all s.level (.neg (.conj G0 left))
  let uR := E.all s.level (.neg (.conj G0 right))
  let w := E.p s.level (bound (neg uL::C))
  let g := E.guard s w
  let l := E.plug w 0 left
  let r := E.plug w 0 right
  let F := [pos g,pos l,pos (.conj g l),neg (.neg (.conj g l)),neg uL]++C
  let D := [neg (.conj g r),pos (.neg (.conj g r)),pos uR]++F
  neg r::D

theorem exShape {k : Nat} {s : SortTy} {left right : E} {C : Br} {p : Plan}
    (fit : s.level < k)
    (hp : pos (.neg (.all s.level (.neg (.conj (.guard s (.slot 0)) left)))) ∈ C)
    (hn : neg (.neg (.all s.level (.neg (.conj (.guard s (.slot 0)) right)))) ∈ C)
    (hg : OK k [] (.guard s (.p s.level (bound (neg (.all s.level (.neg
      (.conj (.guard s (.slot 0)) left)))::C)))) .fm)
    (child : Valid k (exCut s left right C) p) :
    let aL := E.conj (.guard s (.slot 0)) left
    let aR := E.conj (.guard s (.slot 0)) right
    let uL := E.all s.level (.neg aL)
    let uR := E.all s.level (.neg aR)
    let a := bound (neg uL::C)
    let w := E.p s.level a
    let g := E.guard s w
    let l := E.plug w 0 left
    let r := E.plug w 0 right
    let F := [pos g,pos l,pos (.conj g l),neg (.neg (.conj g l)),neg uL]++C
    let D := [neg (.conj g r),pos (.neg (.conj g r)),pos uR]++F
    Valid k C (StockNatMatrixCov.notT uL (StockNatMatrixCov.fresh s.level (.neg aL) a
      (StockNatMatrixCov.notF (.conj g l) (StockNatMatrixCov.andT g l
        (StockNatMatrixCov.notF uR (StockNatMatrixCov.allT s.level (.neg aR) w
          (StockNatMatrixCov.notT (.conj g r) (StockNatMatrixCov.andF g r
            (ready (StockCanonicalSpec.identity g (neg g::D))) p)))))))) := by
  let aL := E.conj (.guard s (.slot 0)) left
  let aR := E.conj (.guard s (.slot 0)) right
  let uL := E.all s.level (.neg aL)
  let uR := E.all s.level (.neg aR)
  let a := bound (neg uL::C)
  let w := E.p s.level a
  let g := E.guard s w
  let l := E.plug w 0 left
  let r := E.plug w 0 right
  let F := [pos g,pos l,pos (.conj g l),neg (.neg (.conj g l)),neg uL]++C
  let D := [neg (.conj g r),pos (.neg (.conj g r)),pos uR]++F
  have hereG : pos g ∈ neg g::D :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have I : Valid k (neg g::D) (ready (StockCanonicalSpec.identity g (neg g::D))) :=
    identity hg hereG (List.Mem.head _)
  have ch := andF (List.Mem.head (pos (.neg (.conj g r))::pos uR::F)) I child
  have n := notT (List.Mem.head (pos uR::F)) ch
  have eqR := openedConj s w right (show ClosedAt 0 w from trivial)
  have m : Valid k (pos (E.plug w 0 (.neg aR))::pos uR::F)
      (StockNatMatrixCov.notT (.conj g r)
        (StockNatMatrixCov.andF g r (ready (StockCanonicalSpec.identity g (neg g::D))) p)) := by
    rw [eqR]
    exact n
  have mounted := allT (List.Mem.head F) (.p fit) m
  have old : neg (.neg uR) ∈ F :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hn))))
  have body := notF (List.Mem.head _) (andT (List.Mem.head _) (notF old mounted))
  apply notT hp
  apply fresh (List.Mem.head _) (Nat.le_refl _)
  rw [openedConj s w left (show ClosedAt 0 w from trivial)]
  exact body

theorem pushEq (ν : Names) (s : SortTy) (w : E) :
    StockNominalShells.push ν s w = StockGroundSource.insertName ν s 0 w := by
  funext t i
  by_cases e : t = s
  · subst t
    cases i <;> simp [StockNominalShells.push,StockGroundSource.insertName]
  · simp [StockNominalShells.push,StockGroundSource.insertName,e]

theorem plugEnter (H : Frame) (left : ∀ s i, ClosedAt 0 (H.namesL s i))
    (s : SortTy) (n : Nat) (C : Br) (i : Nat) (f : Fm) :
    E.plug (.p s.level n) 0 (form (enter H.namesL s) f) =
      form (H.enter s (.p s.level n) C i).namesL f := by
  change _ = form (StockNominalShells.push H.namesL s (.p s.level n)) f
  rw [pushEq]
  exact formOpen H.namesL left s (.p s.level n) trivial f

end StockNatCovBinders
