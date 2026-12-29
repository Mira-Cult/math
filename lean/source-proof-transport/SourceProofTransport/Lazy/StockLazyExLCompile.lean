import SourceProofTransport.Lazy.StockLazyEigenCompile

set_option warningAsError true

namespace StockLazyEigenCompile
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyLogicalPlan
open StockCanonicalArc (Op Hop Wanted)
open StockLazyRouteEnv (Grow localRole)
open StockLazyQuantGuardMacro (inst)

def exBody (G B : E) := E.neg (.conj G B)
def exU (s : Nat) (G B : E) := E.all s (exBody G B)

def exHops (s n : Nat) (G B : E) (slot : Option Nat) : List Hop :=
  let g := inst s n G
  let b := inst s n B
  [
    ⟨.notT (exU s G B),slot⟩,
    ⟨.fresh s (exBody G B) n,some 0⟩,
    ⟨.notF (.conj g b),some 0⟩,
    ⟨.andT g b,some 0⟩
  ]

def exBeforeFresh (site : Site) (s : Nat) (G B : E) (F : Frame) : Frame :=
  ⟨localRole site 0 F,neg (exU s G B)⟩::F

def exFreshFrame (site : Site) (s n : Nat) (G B : E) (F : Frame) : Frame :=
  ⟨localRole site 1 (exBeforeFresh site s G B F),neg (E.plug (.p s n) 0 (exBody G B))⟩::
    exBeforeFresh site s G B F

def exAfterNotF (site : Site) (s n : Nat) (G B : E) (F : Frame) : Frame :=
  ⟨localRole site 2 (exFreshFrame site s n G B F),pos (.conj (inst s n G) (inst s n B))⟩::
    exFreshFrame site s n G B F

def exBodyFrame (site : Site) (s n : Nat) (G B : E) (F : Frame) : Frame :=
  let f := exAfterNotF site s n G B F
  ⟨localRole site 3 f,pos (inst s n G)⟩ :: ⟨edgeRole (site++[3]) f 1,pos (inst s n B)⟩ :: f

theorem exHops_frame (site : Site) (s n : Nat) (G B : E) (F : Frame) (slot : Option Nat) :
    endFrame site 0 F (exHops s n G B slot) = exBodyFrame site s n G B F := rfl

structure ExLActivation (R : Root) (k : Nat) (F : Frame) (site : Site) (s n : Nat) (G B : E) where
  original : StockLazyQuantRun.Family R k s n (exBody G B) (exBeforeFresh site s G B F)
    (localRole site 1 (exBeforeFresh site s G B F))
  owner : Role
  focus : Read F owner (pos (.neg (exU s G B)))

/-- An original ExL first performs an actual NotT, then owns a scoped
family. The source View is the original nested eigen child sought
by Route, not another proof of the same signed conclusion. -/
def compileExL {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    {W : Wanted} {s n : Nat} {G B : E} {slot : Option Nat} (r : Route R k F u W)
    (authored : W.reads = exHops s n G B slot) :
    ExLActivation R k F u.source.path s n G B := by
  let old := authored ▸ r.trace
  have e : exBodyFrame u.source.path s n G B F = r.roof :=
    (exHops_frame _ _ _ _ _ _ _).symm.trans (endFrame_exact old)
  let view : View R k (exBodyFrame u.source.path s n G B F) := e.symm ▸ r.view
  cases old with
  | more intro tail =>
    cases tail with
    | more first _ =>
      have enough : bound (bracket (exBeforeFresh u.source.path s G B F)) ≤ n :=
        of_decide_eq_true first.constraint
      let rd := StockLazyRouteEnv.principalRead intro.focus (m:=pos (.neg (exU s G B))) rfl
      let fq := StockLazyRouteEnv.principalRead first.focus (m:=neg (exU s G B)) rfl
      exact ⟨⟨enough,RichGentzen.Internal.room fq.2.mem enough,
        .notF (.conj (inst s n G) (inst s n B)) (localRole u.source.path 2 (exFreshFrame u.source.path s n G B F))
          ⟨0,rfl⟩ (.andT (inst s n G) (inst s n B) _ _ ⟨0,rfl⟩ (.view view))⟩,rd.1,rd.2⟩

def ExLActivation.capture {R : Root} {k : Nat} {C F : Frame} {site : Site} {s n : Nat} {G B : E}
    (x : ExLActivation R k F site s n G B) (env : StockReadyAll.Env k C F) :
    StockReadyAll.Env k C (exBeforeFresh site s G B F) :=
  .cons (.negOut (env.read x.focus)) env

/-- First observable ExL seam: the carrier is negOut of the exact
selected proof, not an invented neutral or an already-entered Fresh. -/
theorem ExLActivation.notT_eager {R : Root} {k : Nat} {C F : Frame} {site : Site}
    {s n : Nat} {G B : E} (x : ExLActivation R k F site s n G B)
    (env : StockReadyAll.Env k C F) (p : StockReadyAll.SourceTree k (exBeforeFresh site s G B F)) :
    StockReadyAll.step (.exec (.notT (exU s G B) _ x.focus p) env) =
      .go (.exec p (x.capture env)) := rfl

theorem exExactFromInfer {X : StockLogicalInput23.Frame} {c : Ctx} {src dst : Site}
    {s : SortTy} {a : Fm} {q parent : Z3Source.Seq} {d : Pf} {W : Wanted}
    (p : infer c (.exL s a q d) = some parent)
    (e : StockCanonicalArc.eigenRecipe X c src dst (.exL s a q d) = some W) :
    let B := form (RichGentzen.enter X.names s) a
    W.reads =
      exHops s.level (bound (neg (exU s.level (StockNominalShells.G0 s) B) ::
        StockNominalShells.bracket X.names c parent))
        (StockNominalShells.G0 s) B
        (some (StockLogicalBase.physical c parent 0 (.old .left 0))) := by
  cases v : infer (c.push s) d with
  | none => simp [StockCanonicalArc.eigenRecipe,p,v] at e
  | some child =>
    simp [StockCanonicalArc.eigenRecipe,p,v] at e
    cases e
    rfl

structure SelectedExL (R : Root) (k : Nat) (F : Frame) (site : Site) where
  s : Nat
  n : Nat
  G : E
  B : E
  pending : ExLActivation R k F site s n G B

def fromExLHead {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (h : SealedHead R k F u) : Option (SelectedExL R k F u.source.path) :=
  match src : u.source.cursor.proof with
  | .exL s a q d =>
    let X := scopeFrame u.source.cursor
    let c := u.source.cursor.ctx
    match compiled : StockCanonicalArc.eigenRecipe X c u.source.path u.source.cursor.targetPath
        (.exL s a q d) with
    | none => none
    | some W => by
      have shape : h.arcs = [W] := by
        have old := h.actual
        unfold recipeChoices at old
        simp [src,X,c,compiled] at old
        exact old.1.symm
      let paths : Children R k F u [W] := shape ▸ h.suspended
      cases paths with
      | cons route other =>
        have roof := u.source.checked
        rw [src] at roof
        exact some ⟨_,_,_,_,compileExL route (exExactFromInfer roof compiled)⟩
  | _ => none


/-- Three exact local v2 commands for a real held family and an actual
neutral antecedent selector. The first carries negOut through the machine;
the second alone exposes NotT; Fresh is only after its new ordered row. -/
theorem exNegOut_go {k s n : Nat} {C F : Frame} {G B : E} {r j : Role}
    (a : Read C j (pos (.neg (exU s G B))))
    (roof : bound (bracket F) ≤ n) (body : (exBody G B).roof ≤ n)
    (p : StockReadyAll.SourceTree k (⟨r,neg (E.plug (.p s n) 0 (exBody G B))⟩::F))
    (g : StockReadyAll.Env k C F) :
    StockReadyAll.step (.play (.family roof body p g) (.negOut (.neutral a)) (.nil (exU s G B))) =
      .go (.play (.neutral a) (.affirm (.castP (.nil (exU s G B)) (.family roof body p g)))
        (.nil (E.neg (exU s G B)))) := rfl

theorem exNegOut_open {k s : Nat} {C : Frame} {G B : E} {j : Role}
    (a : Read C j (pos (.neg (exU s G B))))
    (w : StockReadyAll.Value k C (pos (exU s G B))) :
    let x := StockReadyAll.newRole C j 0
    let row : Row := ⟨x,neg (exU s G B)⟩
    StockReadyAll.step (.play (.neutral a) (.affirm (.castP (.nil (exU s G B)) w))
      (.nil (E.neg (exU s G B)))) =
      .notT (exU s G B) x a
        (.play ((.castP (.nil (exU s G B)) w : StockReadyAll.Value k C _).lift row)
          (.neutral ⟨0,rfl⟩) (.nil (exU s G B))) := rfl

theorem exNegOut_realFresh {k s n : Nat} {C F : Frame} {G B : E} {r j : Role}
    (_a : Read C j (pos (.neg (exU s G B))))
    (roof : bound (bracket F) ≤ n) (body : (exBody G B).roof ≤ n)
    (p : StockReadyAll.SourceTree k (⟨r,neg (E.plug (.p s n) 0 (exBody G B))⟩::F))
    (g : StockReadyAll.Env k C F) :
    let x := StockReadyAll.newRole C j 0
    let row : Row := ⟨x,neg (exU s G B)⟩
    let q := StockReadyAll.newRole (row::C) x 0
    let m := bound (bracket (row::C))
    let z : Row := ⟨q,neg (E.plug (.p s m) 0 (exBody G B))⟩
    StockReadyAll.step (.play
      ((.castP (.nil (exU s G B)) (.family roof body p g) : StockReadyAll.Value k C _).lift row)
      (.neutral ⟨0,rfl⟩) (.nil (exU s G B))) =
      .fresh s (exBody G B) m q ⟨0,rfl⟩ (Nat.le_refl _)
        (.exec (StockScopeReady.rebase p roof body m) (.cons (.neutral ⟨0,rfl⟩) ((g.lift row).lift z))) := by
  rfl


namespace ExSmoke
open StockLazyLogicalPlan.Smoke
def actual : Option (Nat × Site × Nat) := do
  let z ← prepare exLeftH
  let q ← fromExLHead z
  pure (q.pending.focus.slot,q.pending.original.code.path,q.n)

set_option maxHeartbeats 1800000 in
theorem actualSource : actual = some (0,[0],0) := by decide

theorem unsupportedRole : ((prepare exH0).bind fromExLHead).isNone = true := by decide

end ExSmoke

#print axioms fromExLHead
#print axioms exNegOut_realFresh
end StockLazyEigenCompile
