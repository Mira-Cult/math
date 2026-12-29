import SourceProofTransport.Lazy.StockLazyStructuralRun
import SourceProofTransport.Lazy.StockLazyQuantRun
import SourceProofTransport.Source.StockCanonicalArcAll

set_option warningAsError true

namespace StockLazyLogicalPlan

open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor nominal moveWith)
open StockLazyShellLocal
open StockCanonicalArc (Op Hop Wanted)
open StockCanonicalArcAll (WitnessWanted)
abbrev SourceFrame := StockLogicalInput23.Frame
abbrev GuardRequest := StockLogicalInput23.GuardRequest

def scopeFrame (c : Cursor) : SourceFrame :=
  ⟨nominal c.binders,c.binders.map fun z => ⟨z.issuer,z.sort,z.nominal⟩⟩

/-- The same one-head audited recipe selection, but no material CutTree
field is given to the node. All admissible logical head arities are explicit. -/
def recipeChoices (c : Cursor) (src : Site) : Option (List Wanted × Option GuardRequest) := do
  let F := scopeFrame c
  let ctx := c.ctx
  let t := c.targetPath
  let p := c.proof
  match p with
  | .cut .. =>
    let l ← StockCanonicalArc.cutRecipe F ctx src t p 0
    let r ← StockCanonicalArc.cutRecipe F ctx src t p 1
    pure ([l,r],none)
  | .wkL .. | .wkR .. | .ctrL .. | .ctrR .. | .unfocusL .. | .unfocusR .. =>
    let x ← StockCanonicalArc.structuralRecipe F ctx src t p
    pure ([x],none)
  | .negL .. | .negR .. | .andL1 .. | .andL2 .. | .impR .. =>
    let x ← StockCanonicalArcAll.logical F ctx src t p 0
    pure ([x],none)
  | .andR .. | .impL .. | .orL .. =>
    let l ← StockCanonicalArcAll.logical F ctx src t p 0
    let r ← StockCanonicalArcAll.logical F ctx src t p 1
    pure ([l,r],none)
  | .orR1 .. | .orR2 .. =>
    let x ← StockCanonicalArc.orInjectRecipe F ctx src t p
    pure ([x],none)
  | .allR .. | .exL .. =>
    let x ← StockCanonicalArc.eigenRecipe F ctx src t p
    pure ([x],none)
  | .allL .. | .exR .. =>
    let x ← StockCanonicalArcAll.specializes F ctx src t p
    pure ([x.body],some x.guardQuery)
  | .id .. | .botL => pure ([],none)
  | _ => none

private theorem map_bind_det {A B D : Type} (x : Option A) (cont : A → Option B) (f : B → D) :
    (x.bind cont).map f = x.bind (fun u => (cont u).map f) := by
  cases x <;> rfl

theorem sameArms {c : Cursor} {src : Site} {p : CutTree} :
    (recipeChoices c src).map Prod.fst =
      StockCanonicalArcAll.Node.arms ⟨scopeFrame c,c.ctx,src,c.targetPath,c.proof,p⟩ := by
  cases h : c.proof <;>
    simp only [recipeChoices,StockCanonicalArcAll.Node.arms,h,Option.bind_eq_bind,map_bind_det] <;> rfl

def Op.added : Op → Br
  | .cutL x | .notT x => [neg x]
  | .cutR x | .notF x => [pos x]
  | .andT x y => [pos x,pos y]
  | .andF1 x _ => [neg x]
  | .andF2 _ y => [neg y]
  | .allT _ a w => [pos (E.plug w 0 a)]
  | .fresh s a n => [neg (E.plug (.p s n) 0 a)]

def makeRows (site : Site) (C : Frame) (tag : Nat) (B : Br) : Frame :=
  (B.zipIdx).map fun (m,i) =>
    ⟨edgeRole (site++[tag]) C i,m⟩

theorem makeRows_bracket (site : Site) (C : Frame) (tag : Nat) (B : Br) :
    bracket (makeRows site C tag B) = B := by
  unfold bracket makeRows
  simp [List.map_map,Function.comp_def]

inductive Port (C : Frame) (h : Hop) : Type where
  | free : h.principal = none → h.op.principal = none → Port C h
  | found (i : Nat) (m : Signed) (r : Role) : h.principal = some i → h.op.principal = some m →
      (d : Read C r m) → d.slot = i → Port C h

def resolvedPort (C : Frame) (h : Hop) : Option (Port C h) :=
  match slot : h.principal, sign : h.op.principal with
  | none, none => some (.free slot sign)
  | some i, some a =>
    match actual : C[i]? with
    | none => none
    | some row =>
      if own : row.sign = a then
        have hit : C[i]? = some ⟨row.role,a⟩ := by
          rw [actual]
          rcases row with ⟨q,m⟩
          cases own
          rfl
        some (.found i a row.role slot sign ⟨i,hit⟩ rfl)
      else none
  | _,_ => none

structure PaidHop (k : Nat) (site : Site) (tag : Nat) (F : Frame) (h : Hop) where
  focus : Port F h
  constraint : h.op.localOK k (bracket F) = true

inductive Walk (k : Nat) (site : Site) : Nat → Frame → List Hop → Frame → Type where
  | done {n : Nat} {C : Frame} : Walk k site n C [] C
  | more {n : Nat} {C D : Frame} {h : Hop} {tail : List Hop} :
      PaidHop k site n C h →
      Walk k site (n+1) (makeRows site C n (Op.added h.op)++C) tail D →
      Walk k site n C (h::tail) D

def checkWalk (k : Nat) (site : Site) (tag : Nat) (C : Frame) : (hs : List Hop) →
    Option ((D : Frame) × Walk k site tag C hs D)
  | [] => some ⟨C,.done⟩
  | h::hs => do
    let f ← resolvedPort C h
    if localOK : h.op.localOK k (bracket C) = true then
      let ⟨D,path⟩ ← checkWalk k site (tag+1) (makeRows site C tag (Op.added h.op)++C) hs
      pure ⟨D,.more ⟨f,localOK⟩ path⟩
    else none
termination_by structural hs => hs

def chooseRoute (C : Frame) : List Nat → Option ((D : Frame) × ThinMap C D)
  | [] => some ⟨[],.nil⟩
  | i::more =>
    match hit : C[i]? with
    | none => none
    | some row => do
      let ⟨D,t⟩ ← chooseRoute C more
      pure ⟨row::D,.cons ⟨i,hit⟩ t⟩

def routeIndices {C D : Frame} : ThinMap C D → List Nat
  | .nil => []
  | .cons h t => h.slot :: routeIndices t

theorem chooseRoute_exact {C : Frame} {is : List Nat} {d : (D : Frame) × ThinMap C D}
    (h : chooseRoute C is = some d) : routeIndices d.2 = is := by
  induction is generalizing d with
  | nil =>
    cases Option.some.inj h
    rfl
  | cons i tail ih =>
    unfold chooseRoute at h
    split at h
    · contradiction
    · rename_i row readAt
      cases eq : chooseRoute C tail with
      | none => simp [eq] at h
      | some u =>
        have e : (⟨row::u.1,.cons ⟨i,readAt⟩ u.2⟩ : (D : Frame) × ThinMap C D) = d := by
          simpa [eq] using h
        cases e
        change i :: routeIndices u.2 = i::tail
        rw [ih eq]

structure Route (R : Root) (k : Nat) (F : Frame) (parent : Handle R k F) (W : Wanted) where
  roof : Frame
  trace : Walk k parent.source.path 0 F W.reads roof
  view : View R k roof
  arrived : view.h.source.path = parent.source.path ++ [W.arc.formArc.arm]
  target : view.h.source.cursor.targetPath = parent.source.cursor.targetPath ++ W.arc.formArc.thinPath ++ [0]
  child : view.h.source.cursor.proof = W.authoredChild
  signs : bracket roof = W.arc.formArc.added ++ bracket F
  scope : (scopeFrame view.h.source.cursor).scope = W.inner.scope
  inherited : StockCanonicalArc.incidence parent.source.cursor.ctx parent.source.header W.arc =
    some (routeIndices view.pull)

def attachChild {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (W : Wanted) :
    Option (Route R k F u W) := do
  let ⟨D,walk⟩ ← checkWalk k u.source.path 0 F W.reads
  if order : bracket D = W.arc.formArc.added ++ bracket F then
    match slots : StockCanonicalArc.incidence u.source.cursor.ctx u.source.header W.arc with
    | none => none
    | some ids =>
      match selected : chooseRoute D ids with
      | none => none
      | some pair =>
        let arm := W.arc.formArc.arm
        match hop : moveWith (fun _ => some u.source.header) u.source.cursor arm with
        | none => none
        | some child =>
          if site : child.targetPath = u.source.cursor.targetPath ++ W.arc.formArc.thinPath ++ [0] then
            if source : child.proof = W.authoredChild then
              if scopeOK : (scopeFrame child).scope = W.inner.scope then
                if checked : infer child.ctx child.proof = some W.innerQ then
                  if orderQ : bracket pair.1 =
                      StockNominalShells.bracket (nominal child.binders) child.ctx W.innerQ then
                    if size : child.ctx.length = k then
                      if good : well k (bracket pair.1) = true then
                        let v := u.child arm child hop W.innerQ checked size orderQ good
                        some ⟨D,walk,⟨pair.1,v,pair.2⟩,rfl,site,source,order,scopeOK,
                          slots.trans (congrArg some (chooseRoute_exact selected).symm)⟩
                      else none
                    else none
                  else none
                else none
              else none
            else none
          else none
  else none

inductive Children (R : Root) (k : Nat) (F : Frame) (u : Handle R k F) : List Wanted → Type where
  | nil : Children R k F u []
  | cons {head : Wanted} {tail : List Wanted} :
      Route R k F u head → Children R k F u tail → Children R k F u (head::tail)

def children {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) :
    (xs : List Wanted) → Option (Children R k F u xs)
  | [] => some .nil
  | x::xs => do
    let r ← attachChild u x
    let t ← children u xs
    pure (.cons r t)

structure SealedHead (R : Root) (k : Nat) (F : Frame) (u : Handle R k F) where
  arcs : List Wanted
  guard : Option GuardRequest
  actual : recipeChoices u.source.cursor u.source.path = some (arcs,guard)
  suspended : Children R k F u arcs

def prepare {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) :
    Option (SealedHead R k F u) := do
  match actual : recipeChoices u.source.cursor u.source.path with
  | none => none
  | some (arcs,guard) =>
      let caps ← children u arcs
      pure ⟨arcs,guard,actual,caps⟩

/-- A separate gate on the actual selected guard work. Neither source
preparation nor this equality test runs a Number/Good producer. -/
def SealedHead.admitGuard {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (s : SealedHead R k F u) (packet : GuardRequest) : Bool :=
  decide (s.guard = some packet)

theorem SealedHead.noCrossedGuard {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (s : SealedHead R k F u) {packet : GuardRequest} (h : s.guard ≠ some packet) :
    s.admitGuard packet = false := by simp [SealedHead.admitGuard,h]

#print axioms sameArms
#print axioms checkWalk
#print axioms attachChild
end StockLazyLogicalPlan
namespace StockLazyLogicalPlan
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal Binder)
open StockLazyShellLocal

theorem nominalInstance (bs : List Binder) {c : Ctx} {s : SortTy} (w : Tm)
    (hw : w.has c s = true) (a : Fm) :
    E.plug (obj (nominal bs) w) 0 (form (enter (nominal bs) s) a) =
      form (nominal bs) (a.subst s 0 w) := by
  have ground (t : SortTy) (i : Nat) : StockGroundTarget.ClosedAt 0 (nominal bs t i) := by
    obtain ⟨j,h⟩ := nominalP bs t i
    rw [h]
    trivial
  exact StockGroundSource.formInstantiate (nominal bs) ground w ((OpenWf.tm_has w c s).mp hw).2 a

def Route.fire {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F} {W : StockCanonicalArc.Wanted}
    (r : Route R k F u W) (arrived : StockLazyRun.Env R k C r.roof) : StockLazyRun.Cmd R k C :=
  .pull r.view arrived

theorem Route.selected_pull {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F} {W : StockCanonicalArc.Wanted}
    (hk : 1 < k) (r : Route R k F u W) (arrived : StockLazyRun.Env R k C r.roof) :
    StockLazyRun.next hk (r.fire arrived) = .go (.source r.view.h (arrived.pull r.view.pull)) := rfl

def SealedHead.serveGuard {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (h : SealedHead R k F u) (packet : GuardRequest) (kit : StockLogicalInput23.NatKit) :
    Option (StockLogicalInput23.GuardBasis × CutTree) :=
  if h.admitGuard packet then StockLogicalInput23.provideGuard kit packet else none

theorem SealedHead.wrongRequestNoCall {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (h : SealedHead R k F u) (kit : StockLogicalInput23.NatKit) (packet : GuardRequest)
    (distinct : h.guard ≠ some packet) : h.serveGuard packet kit = none := by
  rw [serveGuard,h.noCrossedGuard distinct]
  rfl

theorem SealedHead.strictGuard {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (h : SealedHead R k F u) (kit : StockLogicalInput23.NatKit) (packet : GuardRequest)
    {b : StockLogicalInput23.GuardBasis} {out : CutTree} (served : h.serveGuard packet kit = some (b,out)) :
    h.guard = some packet ∧ out.check packet.context.length packet.goal = true := by
  unfold serveGuard at served
  split at served
  · rename_i own
    refine ⟨of_decide_eq_true own,?_⟩
    unfold StockLogicalInput23.provideGuard at served
    cases key : StockLogicalInput23.variableKey packet.witness with
    | none =>
      rw [key] at served
      by_cases sort : packet.sort = .nat
      · simp only [sort,ite_true] at served
        cases payload : kit packet with
        | none => simp [payload] at served
        | some p =>
          by_cases audit : p.check packet.context.length packet.goal = true
          · have both : StockLogicalInput23.GuardBasis.finiteNatKit = b ∧ p = out := by
              simpa [payload,audit] using served
            simpa [← both.2] using audit
          · simp [payload,audit] at served
      · simp [sort] at served
    | some t =>
      rw [key] at served
      cases spot : StockLogicalInput23.keyIndex t (StockLogicalInput23.guardKeys packet.context) with
      | none => simp [spot] at served
      | some i =>
        by_cases selected : t.sort = packet.sort ∧
            packet.goal[packet.prefixLen+i]? = some (pos packet.negative)
        · let p := StockLogicalBase.embed (StockCanonicalSpec.identity packet.negative packet.goal)
          by_cases audit : p.check packet.context.length packet.goal = true
          · have both : StockLogicalInput23.GuardBasis.variable t (packet.prefixLen+i) = b ∧ p = out := by
              simpa [spot,selected,p,audit] using served
            simpa [← both.2] using audit
          · simp [spot,selected,p,audit] at served
        · simp [spot,selected] at served
  · contradiction

def Children.addresses {R : Root} {k : Nat} {F : Frame} {u : Handle R k F} {xs : List StockCanonicalArc.Wanted} :
    Children R k F u xs → List (Site × Site × List Nat)
  | .nil => []
  | .cons r tail =>
    (r.view.h.source.path,r.view.h.source.cursor.targetPath,routeIndices r.view.pull)::tail.addresses

namespace Smoke

def base : Ctx := [0,2]
def x (i : Nat) : Tm := .setVar .nat i
def s : SortTy := .set .nat
def eqX (i : Nat) : Fm := .eq s (x i) (x i)
-- The matrix quantifies another variable of the SAME sort. The outer
-- witness is at de Bruijn 1 below it; using index 0 would capture the wrong Y.
def matrix : Fm := .all s (eqX 1)
def proofTheta (i : Nat) : Pf := .allR s (eqX (i+1)) ⟨[],[]⟩ (.eqRefl s (x (i+1)))
def existential : Fm := .ex s matrix
def existRoot (i : Nat) : Root := ⟨base,.exR s matrix (x i) (proofTheta i)⟩
def existQ : Z3Source.Seq := ⟨[],[existential]⟩
def exH0 := rootHandle (existRoot 0) existQ rfl (by decide)
def exH1 := rootHandle (existRoot 1) existQ rfl (by decide)

def allLeftRoot : Root :=
  ⟨base,.allL s matrix (x 1) (.id (matrix.subst s 0 (x 1)))⟩
def allLeftQ : Z3Source.Seq := ⟨[.all s matrix],[matrix.subst s 0 (x 1)]⟩
def allLeftH := rootHandle allLeftRoot allLeftQ rfl (by decide)

def openedExist : Pf := .exR s matrix (x 0) (.id (matrix.subst s 0 (x 0)))
def exLeftRoot : Root := ⟨Ctx.empty 2,.exL s matrix ⟨[],[existential]⟩ openedExist⟩
def exLeftQ : Z3Source.Seq := ⟨[existential],[existential]⟩
def exLeftH := rootHandle exLeftRoot exLeftQ rfl (by decide)

/-- Pure source head compiler: one body View per quantified source head.
This does not call a guard or material provider. -/
example : (prepare exH0).isSome = true := by decide
example : (prepare exH1).isSome = true := by decide
example : (prepare allLeftH).isSome = true := by decide
example : (prepare exLeftH).isSome = true := by decide

def witnessAt {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (h : Option (SealedHead R k F u)) : Option E := do
  let c ← h
  let g ← c.guard
  pure g.object

example : witnessAt (prepare exH0) = some (.p 1 0) := by decide
example : witnessAt (prepare exH1) = some (.p 1 1) := by decide
example : witnessAt (prepare allLeftH) = some (.p 1 1) := by decide

def admitOwn {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (h : Option (SealedHead R k F u)) : Option Bool := do
  let c ← h
  let g ← c.guard
  pure (c.admitGuard g)

def cross : Option Bool := do
  let c ← prepare exH0
  let z ← prepare exH1
  let g ← z.guard
  pure (c.admitGuard g)

example : admitOwn (prepare exH0) = some true := by decide
example : cross = some false := by decide

def servedEx0 : Option (StockLogicalInput23.GuardBasis × CutTree) := do
  let c ← prepare exH0
  let g ← c.guard
  c.serveGuard g StockLogicalInput23.noKit

def servedAllL : Option (StockLogicalInput23.GuardBasis × CutTree) := do
  let c ← prepare allLeftH
  let g ← c.guard
  c.serveGuard g StockLogicalInput23.noKit

theorem selectedExGuard : servedEx0.map Prod.fst = some (.variable ⟨s,0⟩ 4) := by decide
theorem selectedAllGuard : servedAllL.map Prod.fst = some (.variable ⟨s,1⟩ 4) := by decide

def A : Fm := .memN .zero 0
def idA : Pf := .id A
def andLeftRoot (right : Bool) : Root :=
  ⟨base,if right then .andL2 A idA else .andL1 A idA⟩
def andLeftQ : Z3Source.Seq := ⟨[.and A A],[A]⟩
def andLeftH (right : Bool) :=
  rootHandle (andLeftRoot right) andLeftQ (by cases right <;> rfl) (by cases right <;> decide)

def chooseAdd (right : Bool) : Option (List (Site × Site × List Nat)) :=
  (prepare (andLeftH right)).map fun h => h.suspended.addresses

/-- Same printed conjunct, distinct actual introduced operand. Old
guards (2,3) and right occurrence (5) are kept in their stated order. -/
example : chooseAdd false = some [([0],[0,0],[2,3,0,5])] := by decide
example : chooseAdd true = some [([0],[0,0],[2,3,1,5])] := by decide

def impLRoot : Root := ⟨base,.impL (.wkR A idA) (.wkL A idA)⟩
def impLQ : Z3Source.Seq := ⟨[.imp A A,A],[A]⟩
def impLH := rootHandle impLRoot impLQ rfl (by decide)
def impRRoot : Root := ⟨base,.impR idA⟩
def impRQ : Z3Source.Seq := ⟨[],[.imp A A]⟩
def impRH := rootHandle impRRoot impRQ rfl (by decide)
example : (prepare impLH).map (fun z => z.arcs.length) = some 2 := by decide
example : (prepare impRH).map (fun z => z.arcs.length) = some 1 := by decide

end Smoke

end StockLazyLogicalPlan
namespace StockLazyLogicalPlan
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal
open StockCanonicalArc (Hop Wanted)

def guardSteps : List Hop → Option (List Hop)
  | [] => none
  | h::tail =>
    match h.op with
    | .andF2 a b => some [{ h with op := .andF1 a b }]
    | _ => (guardSteps tail).map (h::·)

structure GuardAperture (R : Root) (k : Nat) (F : Frame) (u : Handle R k F)
    (h : SealedHead R k F u) where
  source : GuardRequest
  original : h.guard = some source
  steps : List Hop
  D : Frame
  actual : Walk k u.source.path 0 F steps D
  exactRoof : bracket D = source.goal

/-- The sibling is genuinely the opposite field of the original
specialization AndF in this shell. Its typed route ends at the expected
GuardRequest's exact context, before any proof is obtained. -/
def SealedHead.guardAperture {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (h : SealedHead R k F u) : Option (GuardAperture R k F u h) :=
  match root : h.guard with
  | none => none
  | some packet => do
    let [body] := h.arcs | none
    let ops ← guardSteps body.reads
    let ⟨D,tr⟩ ← checkWalk k u.source.path 0 F ops
    if roof : bracket D = packet.goal then
      pure ⟨packet,root,ops,D,tr,roof⟩
    else none

inductive Selected (R : Root) (k : Nat) (F : Frame) (u : Handle R k F)
    (h : SealedHead R k F u) : Type where
  | guard : GuardAperture R k F u h → Selected R k F u h
  | body (w : Wanted) : Route R k F u w → Selected R k F u h

def Children.choose {R : Root} {k : Nat} {F : Frame} {u : Handle R k F} {arcs : List Wanted} :
    Children R k F u arcs → Nat → Option ((w : Wanted) × Route R k F u w)
  | .nil,_ => none
  | @Children.cons _ _ _ _ w _ b _,0 => some ⟨w,b⟩
  | .cons _ rest,i+1 => rest.choose i

/-- Metadata selection only. A left guard probe never initiates a hidden
body materialization; a body probe never runs the guard producer. -/
def SealedHead.select {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (h : SealedHead R k F u) (arm : Option Nat) : Option (Selected R k F u h) :=
  match arm with
  | none => h.guardAperture.map .guard
  | some i => (h.suspended.choose i).map (fun t => .body t.1 t.2)

def Selected.serve {R : Root} {k : Nat} {F : Frame} {u : Handle R k F} {h : SealedHead R k F u}
    (selected : Selected R k F u h) (kit : StockLogicalInput23.NatKit) :
    Option (StockLogicalInput23.GuardBasis × CutTree) :=
  match selected with
  | .guard g => h.serveGuard g.source kit
  | .body _ _ => none

theorem Selected.noGuardOnBody {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    {h : SealedHead R k F u} {w : Wanted} (r : Route R k F u w) (kit : StockLogicalInput23.NatKit) :
    (Selected.body (h:=h) w r).serve kit = none := rfl

namespace Smoke

def selectedBranch {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (h : Option (SealedHead R k F u)) (arm : Option Nat) :
    Option (StockLogicalInput23.GuardBasis × CutTree) := do
  let h ← h
  let suspended ← h.select arm
  suspended.serve StockLogicalInput23.noKit

theorem exR_guard_aperture :
    (prepare exH0).map (fun h => h.guardAperture.isSome) = some true := by decide
theorem allL_guard_aperture :
    (prepare allLeftH).map (fun h => h.guardAperture.isSome) = some true := by decide

example : (selectedBranch (prepare exH0) none).map Prod.fst = some (.variable ⟨s,0⟩ 4) := by decide
example : (selectedBranch (prepare exH0) (some 0)).isSome = false := by decide
example : (selectedBranch (prepare allLeftH) none).map Prod.fst = some (.variable ⟨s,1⟩ 4) := by decide

def nz : Tm := .num .zero
def natMatrix : Fm := .eq .nat (.num (.var 0)) (.num (.var 0))
def natExist : Root := ⟨Ctx.empty 2,.exR .nat natMatrix nz (.eqRefl .nat nz)⟩
def natHeader : Z3Source.Seq := ⟨[],[.ex .nat natMatrix]⟩
def natHeld := rootHandle natExist natHeader rfl (by decide)
def selectedNumber : Option (StockLogicalInput23.GuardBasis × CutTree) := do
  let r ← prepare natHeld
  let k ← r.select none
  k.serve StockTheoryNatCovKits.knownNumbers

/-- The branch actualizes the existing tracked finite Number provider,
not the variable-guard shortcut and not the untouched source body. -/
theorem exactNumberSelected : selectedNumber.map Prod.fst = some .finiteNatKit := by decide

def knownRoot (r : Root) : Bool :=
  match e : infer r.context r.original with
  | none => false
  | some q =>
    if k : 1 < r.context.length then (prepare (rootHandle r q e k)).isSome else false

def fixtures : List Root :=
  [⟨base,.id A⟩, ⟨base,.botL⟩, ⟨base,.wkL A idA⟩, ⟨base,.wkR A idA⟩,
   ⟨base,.ctrL (.wkL A idA)⟩, ⟨base,.ctrR (.wkR A idA)⟩,
   ⟨base,.unfocusL 1 (.wkL A idA)⟩, ⟨base,.unfocusR 1 (.wkR A idA)⟩,
   ⟨base,.cut A (.wkR A idA) (.wkL A idA)⟩,
   ⟨base,.negL idA⟩, ⟨base,.negR idA⟩, impLRoot, impRRoot,
   andLeftRoot false, andLeftRoot true, ⟨base,.andR idA idA⟩,
   ⟨base,.orL idA idA⟩, ⟨base,.orR1 A idA⟩, ⟨base,.orR2 A idA⟩,
   allLeftRoot, StockLazyQuantRun.Smoke.launch, existRoot 0, exLeftRoot]

theorem allAuthoredHeads : fixtures.length = 23 ∧ fixtures.all knownRoot = true :=
  ⟨rfl,by decide⟩

end Smoke
end StockLazyLogicalPlan
