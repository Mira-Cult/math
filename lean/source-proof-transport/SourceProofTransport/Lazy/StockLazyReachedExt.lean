import SourceProofTransport.Lazy.StockLazyReachedLex
import SourceProofTransport.Lazy.StockLazyReadyCutRoute
import SourceProofTransport.Lazy.StockLazyReadyAllR
import SourceProofTransport.Lazy.StockLazyPosShell

set_option warningAsError true

namespace StockLazyReachedExt
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal
open StockLazyReachedLex (Good Fixed negOutSource)
open StockLazyLexSafe (denial)

def SlotGood {R : Root} {k : Nat} {C : Frame} {m : Signed} :
    StockLazyReadyCut.Slot R k C m → Prop
  | .ready v => Good v
  | .loan _ captures => Fixed captures

def Mixed {R : Root} {k : Nat} {C F : Frame} : StockLazyReadyCut.Env R k C F → Prop
  | .nil => True
  | .cons p g => SlotGood p ∧ Mixed g

theorem ofReady {R : Root} {k : Nat} {C F : Frame} (g : StockReadyAll.Env k C F)
    (ok : Fixed g) : Mixed (StockLazyReadyCut.Env.ofReady (R:=R) g) := by
  cases g with
  | nil => trivial
  | cons v r => exact ⟨ok.1,ofReady r ok.2⟩
termination_by structural g

theorem mixedRead {R : Root} {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : StockLazyReadyCut.Env R k C F) (q : Read F r m) (ok : Mixed g) :
    SlotGood (g.read q) := by
  cases g with
  | nil => have h := q.hit; simp at h
  | @cons D x v t =>
    rcases q with ⟨i,hit⟩
    cases i with
    | zero =>
      have same : x = ⟨r,m⟩ := Option.some.inj hit
      cases same
      exact ok.1
    | succ i => exact mixedRead t ⟨i,hit⟩ ok.2
termination_by structural g

theorem mixedPull {R : Root} {k : Nat} {C F D : Frame}
    (g : StockLazyReadyCut.Env R k C F) (p : ThinMap F D) (ok : Mixed g) :
    Mixed (g.pull p) := by
  induction p with
  | nil => exact True.intro
  | cons h t ih => exact ⟨mixedRead g h ok,ih⟩

theorem cutInitial {R : Root} {k : Nat} {C F : Frame}
    (p : StockLazyReadyCut.RightPending R k C F) (ok : Fixed p.capture) :
    Mixed p.rightEnv ∧ Mixed p.enterRight := by
  have h : Mixed p.rightEnv := ⟨ok,ofReady p.capture ok⟩
  exact ⟨h,mixedPull p.rightEnv p.right.pull h⟩

theorem cutActualEntry {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F} {hk : 1 < k}
    {g : StockReadyAll.Env k C F} {p : StockLazyReadyCut.RightPending R k C F}
    (source : StockLazyReadyCut.fromSource u hk g = some p) (safe : Fixed g) :
    Mixed p.rightEnv ∧ Mixed p.enterRight := by
  have identity : p.capture = g := by
    cases c : StockLazyRun.getCache u with
    | none => simp [StockLazyReadyCut.fromSource,c] at source
    | some hc =>
      unfold StockLazyReadyCut.fromSource at source
      simp only [c] at source
      change StockLazyReadyCut.fromShell (reveal hc hk) g = some p at source
      cases d : reveal hc hk <;> simp [StockLazyReadyCut.fromShell,d] at source
      case cut =>
        cases source
        rfl
  exact cutInitial p (identity.symm ▸ safe)

def viewNegOut {k : Nat} {C : Frame} {m : Signed} : StockReadyAll.ViewOf k C m → Prop :=
  match m with
  | .pos _ => fun _ => True
  | .neg _ => fun d => negOutSource d.head.value

theorem viewNegOutSafe {k : Nat} {C : Frame} {m : Signed} (v : StockReadyAll.Value k C m)
    (old : negOutSource v) : viewNegOut (StockReadyAll.signedView v) := by
  cases v
  case neutral => cases m <;> trivial
  case castN z w => exact viewNegOutSafe w old
  all_goals first | exact old | trivial
termination_by structural v

theorem deliveredGood {k : Nat} {C : Frame} {a : E} (v : StockReadyAll.Value k C (neg a))
    (ok : Good v) : Good (StockLazyReadyCut.delivered v) := by
  let d := StockReadyAll.signedView v
  have h := viewNegOutSafe v ok.2.2
  refine ⟨rfl,trivial,?_⟩
  change negOutSource d.head.value
  exact h

theorem selectedForce {R : Root} {k : Nat} {C : Frame} {a : E}
    (p : StockLazyReadyCut.Slot R k C (pos a)) (safe : SlotGood p)
    (q : StockReadyAll.Value k C (neg a)) (given : Good q)
    (r : StockLazyRouteEnv.AtSource R k C)
    (actual : StockLazyReadyCut.force p q = some r) : Fixed r.captured := by
  cases p with
  | ready _ => simp [StockLazyReadyCut.force] at actual
  | loan L old =>
    simp [StockLazyReadyCut.force] at actual
    cases actual
    exact StockLazyReachedLex.pull _ _ ⟨deliveredGood q given,safe⟩

theorem posShellCapture {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : StockLazyPosShell.Field}
    (x : StockLazyPosShell.Plan R k C F site p) (old : Fixed x.env) :
    Fixed x.selected.captured := by
  have pair : Fixed x.pairCapture := ⟨⟨rfl,trivial,trivial⟩,old⟩
  have both : Fixed x.fieldsCapture :=
    ⟨⟨rfl,trivial,trivial⟩,⟨⟨rfl,trivial,trivial⟩,
      StockLazyReachedLex.lift _ _ (StockLazyReachedLex.lift _ _
        (StockLazyReachedLex.lift _ _ pair))⟩⟩
  have final : Fixed x.finalCapture := ⟨⟨rfl,trivial,rfl⟩,both⟩
  exact StockLazyReachedLex.pull _ _ final

theorem freshCapture {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a : E} {r f : Role}
    (x : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (h : Read C f (neg (.all s a))) (ok : Fixed g) :
    Fixed (StockLazyReadyAllR.fresh x g h).capture :=
  ⟨⟨rfl,trivial,trivial⟩,StockLazyReachedLex.lift _ _ ok⟩

theorem requestedCapture {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a t : E} {r : Role}
    (x : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (ht : t.kind k [] = some (.obj s)) (q : StockReadyAll.Value k C (neg (E.plug t 0 a)))
    (ok : Fixed g) (payload : Good q) :
    Fixed (StockLazyReadyAllR.specialize x g ht q).capture :=
  ⟨payload,ok⟩

/-- The current shallow lexical invariant cannot justify the
specialization payload by itself. That missing fact is recursive
source provenance, not a reason to call an arbitrary provider. -/
theorem requestWrapperNotEnough {k : Nat} {C : Frame} {r : Role}
    (q : Read C r (neg E.bot)) (hkind : E.kind k [] E.zero = some (.obj 0)) :
    let badPayload : StockReadyAll.Value k C (neg E.bot) := .negOut (.deny (.neutral q))
    Good (.request (s:=0) (a:=E.bot) E.zero hkind badPayload) ∧ ¬ Good badPayload := by
  constructor
  · exact ⟨rfl,trivial,trivial⟩
  · intro h
    exact Bool.noConfusion h.2.2

/-- Publishing exact checked proof syntax as a suspended source value
retains the producer scope and is not arbitrary held-value injection. -/
theorem materialSuspend {k : Nat} {C F : Frame} {r : Role} {a : E}
    (p : StockReadyAll.SourceTree k (⟨r,neg a⟩::F)) (g : StockReadyAll.Env k C F)
    (ok : Fixed g) {rootRole : Role} :
    Fixed (StockReadyAll.Env.cons (r:=⟨rootRole,pos a⟩) (.suspend p g) g) :=
  ⟨⟨rfl,trivial,trivial⟩,ok⟩

#print axioms cutActualEntry
#print axioms selectedForce
#print axioms requestWrapperNotEnough
end StockLazyReachedExt
