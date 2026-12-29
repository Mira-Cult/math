import SourceProofTransport.Lazy.StockLazyRouteEnv
import SourceProofTransport.Lazy.StockLazyQuantGuardMacro

set_option warningAsError true

namespace StockLazyEigenCompile
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyLogicalPlan
open StockCanonicalArc (Op Hop Wanted)
open StockLazyRouteEnv (Grow localRole)
open StockLazyQuantGuardMacro (Roles GuardFamily inst)

def endFrame (site : Site) (tag : Nat) (F : Frame) : List Hop → Frame
  | [] => F
  | h::hs => endFrame site (tag+1) (Grow site tag F h) hs

theorem endFrame_exact {k : Nat} {site : Site} {tag : Nat} {F D : Frame} {hs : List Hop}
    (w : Walk k site tag F hs D) : endFrame site tag F hs = D := by
  induction w with
  | done => rfl
  | more _ _ ih => exact ih

def allHops (s n : Nat) (G B : E) (slot : Option Nat) : List Hop :=
  let g := inst s n G
  let b := inst s n B
  [
    ⟨.fresh s (.arr G B) n,slot⟩,
    ⟨.notF (.conj g (.neg b)),some 0⟩,
    ⟨.andT g (.neg b),some 0⟩,
    ⟨.notT b,some 1⟩
  ]

def allRoles (site : Site) (s n : Nat) (G B : E) (F : Frame) : Roles :=
  let g := inst s n G
  let b := inst s n B
  let r₀ := localRole site 0 F
  let F₀ := ⟨r₀,neg (.neg (.conj g (.neg b)))⟩::F
  let r₁ := localRole site 1 F₀
  let F₁ := ⟨r₁,pos (.conj g (.neg b))⟩::F₀
  let r₂ := localRole site 2 F₁
  let r₃ := edgeRole (site++[2]) F₁ 1
  let F₂ := ⟨r₂,pos g⟩::⟨r₃,pos (.neg b)⟩::F₁
  ⟨r₀,r₁,r₂,r₃,localRole site 3 F₂⟩

theorem allHops_frame (site : Site) (s n : Nat) (G B : E) (F : Frame) (slot : Option Nat) :
    endFrame site 0 F (allHops s n G B slot) =
      StockLazyQuantGuardMacro.S3 (allRoles site s n G B F) (inst s n G) (inst s n B) F := rfl

/-- Exact compiler output; no alternative proof material is used to find
an eigen role, and root/body scope remains part of Route. -/
theorem authoredAllR {X : StockLogicalInput23.Frame} {c : Ctx} {src dst : Site}
    {s : SortTy} {a : Fm} {q : Z3Source.Seq} {d : Pf} {W : Wanted}
    (e : StockCanonicalArc.eigenRecipe X c src dst (.allR s a q d) = some W) :
    ∃ n slot, W.reads = allHops s.level n (StockNominalShells.G0 s)
      (form (RichGentzen.enter X.names s) a) slot := by
  cases p : infer c (.allR s a q d) with
  | none => simp [StockCanonicalArc.eigenRecipe,p] at e
  | some parent =>
    cases v : infer (c.push s) d with
    | none => simp [StockCanonicalArc.eigenRecipe,p,v] at e
    | some child =>
      simp [StockCanonicalArc.eigenRecipe,p,v] at e
      cases e
      exact ⟨_,_,rfl⟩

structure AllActivation (R : Root) (k : Nat) (C F : Frame) (site : Site) (s n : Nat) (G B : E) where
  roles : Roles
  original : StockLazyQuantGuardMacro.GuardFamily R k s n G B F roles
  owner : Role
  focus : Read F owner (neg (.all s (.arr G B)))
  retained : StockLazyRun.Env R k C F

/-- Converts the actual checked revealed route into the checked Fresh
provider, retaining the same child View and captured environment.
The body bound follows from the original signed Read, not a new axiom. -/
def compileAll {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    {W : Wanted} {s n : Nat} {G B : E} {slot : Option Nat} (r : Route R k F u W)
    (authored : W.reads = allHops s n G B slot) (held : StockLazyRun.Env R k C F) :
    AllActivation R k C F u.source.path s n G B := by
  let old := authored ▸ r.trace
  have e : StockLazyQuantGuardMacro.S3 (allRoles u.source.path s n G B F)
      (inst s n G) (inst s n B) F = r.roof :=
    (allHops_frame _ _ _ _ _ _ _).symm.trans (endFrame_exact old)
  let view : View R k (StockLazyQuantGuardMacro.S3 (allRoles u.source.path s n G B F)
      (inst s n G) (inst s n B) F) := e.symm ▸ r.view
  cases old with
  | more first _ =>
    have enough : bound (bracket F) ≤ n := of_decide_eq_true first.constraint
    let rd := StockLazyRouteEnv.principalRead first.focus (m:=neg (.all s (.arr G B))) rfl
    exact ⟨_,⟨enough,RichGentzen.Internal.room rd.2.mem enough,view⟩,rd.1,rd.2,held⟩

/-- The real ambient negative value decides whether an externally visible
Fresh can open now. It is an exact original slot lookup, not a new owner. -/
def AllActivation.next {R : Root} {k : Nat} {C F : Frame} {site : Site} {s n : Nat} {G B : E}
    (u : AllActivation R k C F site s n G B) :
    StockLazyQuantRun.FreshAction R k C :=
  let q := StockLazyRun.negativeAt (u.retained.read u.focus)
  StockLazyQuantRun.fresh u.original.toFamily u.retained q.owner.2


theorem allExactFromInfer {X : StockLogicalInput23.Frame} {c : Ctx} {src dst : Site}
    {s : SortTy} {a : Fm} {q parent : Z3Source.Seq} {d : Pf} {W : Wanted}
    (p : infer c (.allR s a q d) = some parent)
    (e : StockCanonicalArc.eigenRecipe X c src dst (.allR s a q d) = some W) :
    W.reads =
      allHops s.level (bound (StockNominalShells.bracket X.names c parent))
        (StockNominalShells.G0 s) (form (RichGentzen.enter X.names s) a)
        (some (StockLogicalBase.physical c parent 0 (.old .right 0))) := by
  cases v : infer (c.push s) d with
  | none => simp [StockCanonicalArc.eigenRecipe,p,v] at e
  | some child =>
    simp [StockCanonicalArc.eigenRecipe,p,v] at e
    cases e
    rfl

structure SelectedAll (R : Root) (k : Nat) (C F : Frame) (site : Site) where
  s : Nat
  n : Nat
  G : E
  B : E
  live : AllActivation R k C F site s n G B

def fromAllRHead {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    (h : SealedHead R k F u) (env : StockLazyRun.Env R k C F) :
    Option (SelectedAll R k C F u.source.path) :=
  match src : u.source.cursor.proof with
  | .allR s a q d =>
    let X := scopeFrame u.source.cursor
    let c := u.source.cursor.ctx
    match compiled : StockCanonicalArc.eigenRecipe X c u.source.path u.source.cursor.targetPath
        (.allR s a q d) with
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
        exact some ⟨_,_,_,_,compileAll route (allExactFromInfer roof compiled) env⟩
  | _ => none


theorem AllActivation.next_eager {R : Root} {k : Nat} {C F : Frame} {site : Site}
    {s n : Nat} {G B : E} (u : AllActivation R k C F site s n G B)
    (o : StockLazyRun.Realization R k) :
    (u.next.eager o) =
      StockReadyAll.step (.play
        (.family u.original.roof u.original.bodyRoof
          (u.original.toFamily.code.eager o) (u.retained.eager o))
        ((u.retained.eager o).read u.focus) (.nil (E.all s (.arr G B)))) := by
  let q := StockLazyRun.negativeAt (u.retained.read u.focus)
  have read :
      ((u.retained.eager o).read u.focus) = q.eager (k:=k) :=
    ((StockLazyRun.Env.eager_read o u.retained u.focus).symm.trans
      (StockLazyRun.negativeAt_eager o (u.retained.read u.focus)).symm)
  rw [read]
  change (StockLazyQuantRun.fresh u.original.toFamily u.retained q.owner.2).eager o = _
  rw [StockLazyQuantRun.fresh_eager]
  cases q <;> rfl

#print axioms authoredAllR
#print axioms compileAll
end StockLazyEigenCompile
