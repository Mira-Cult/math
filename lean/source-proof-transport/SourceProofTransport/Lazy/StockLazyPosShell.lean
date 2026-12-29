import SourceProofTransport.Lazy.StockLazyEigenCompile

set_option warningAsError true

namespace StockLazyPosShell
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal StockLazyLogicalPlan
open StockCanonicalArc (Op Hop Wanted)
open StockLazyRouteEnv (Grow localRole)
open StockLazyEigenCompile (endFrame endFrame_exact)

inductive Field where
  | left (keep right : E)
  | right (left keep : E)
  deriving DecidableEq

def Field.A : Field → E
  | .left x _ => .neg x
  | .right x _ => x

def Field.B : Field → E
  | .left _ y => y
  | .right _ y => .neg y

def Field.kept : Field → E
  | .left x _ | .right _ x => x

def Field.slot : Field → Nat
  | .left .. => 0
  | .right .. => 1

def Field.pair (p : Field) := E.conj p.A p.B

def hops (p : Field) (focus : Option Nat) : List Hop :=
  [⟨.notF p.pair,focus⟩,⟨.andT p.A p.B,some 0⟩,⟨.notT p.kept,some p.slot⟩]

def lex1 (site : Site) (F : Frame) (p : Field) : Frame :=
  ⟨localRole site 0 F,pos p.pair⟩::F
def lex2 (site : Site) (F : Frame) (p : Field) : Frame :=
  let X := lex1 site F p
  ⟨localRole site 1 X,pos p.A⟩ :: ⟨edgeRole (site++[1]) X 1,pos p.B⟩ :: X
def lex3 (site : Site) (F : Frame) (p : Field) : Frame :=
  ⟨localRole site 2 (lex2 site F p),neg p.kept⟩ :: lex2 site F p

theorem exactFrame (site : Site) (F : Frame) (p : Field) (focus : Option Nat) :
    endFrame site 0 F (hops p focus) = lex3 site F p := rfl

def livePair (C : Frame) (f : Role) (p : Field) : Row :=
  ⟨StockReadyAll.newRole C f 0,pos p.pair⟩
def liveLeft (C : Frame) (f : Role) (p : Field) : Row :=
  ⟨StockReadyAll.newRole (livePair C f p::C) (livePair C f p).role 0,pos p.A⟩
def liveRight (C : Frame) (f : Role) (p : Field) : Row :=
  ⟨StockReadyAll.newRole (livePair C f p::C) (livePair C f p).role 1,pos p.B⟩
def live (C : Frame) (f : Role) (p : Field) : Frame :=
  liveLeft C f p :: liveRight C f p :: livePair C f p :: C

def Field.read (C : Frame) (f : Role) (p : Field) :
    (r : Role) × Read (live C f p) r (pos (.neg p.kept)) :=
  by
    cases p with
    | left x y => exact ⟨(liveLeft C f (.left x y)).role,⟨0,rfl⟩⟩
    | right x y => exact ⟨(liveRight C f (.right x y)).role,⟨1,rfl⟩⟩

theorem Field.readSlot (C : Frame) (f : Role) (p : Field) :
    (p.read C f).2.slot = p.slot := by cases p <;> rfl

structure Plan (R : Root) (k : Nat) (C F : Frame) (site : Site) (p : Field) where
  body : View R k (lex3 site F p)
  role : Role
  original : Read F role (neg (.neg p.pair))
  env : StockReadyAll.Env k C F
  port : Role
  actual : Read C port (neg (.neg p.pair))
  held : env.read original = .neutral actual

def lensReader {R : Root} {k : Nat} {F : Frame} {u : Handle R k F} {W : Wanted}
    {p : Field} {focus : Option Nat} (r : Route R k F u W)
    (exactOps : W.reads = hops p focus) :
    (f : Role) × Read F f (neg (.neg p.pair)) := by
  let w := exactOps ▸ r.trace
  cases w with
  | more z _ => exact StockLazyRouteEnv.principalRead z.focus rfl

/-- Uses one checked route, exact hop labels, and the actual neutral
captured at the authored receiver. A nonneutral remains at the gate. -/
def compile {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F} {W : Wanted}
    (r : Route R k F u W) (g : StockReadyAll.Env k C F) (p : Field)
    (focus : Option Nat) (e : W.reads = hops p focus) :
    Option (Plan R k C F u.source.path p) :=
  let rd := lensReader r e
  let trace := e ▸ r.trace
  let f := (exactFrame _ _ _ _).symm.trans (endFrame_exact trace)
  let view : View R k (lex3 u.source.path F p) := ⟨r.view.canonical,r.view.h,f.symm ▸ r.view.pull⟩
  match read : g.read rd.2 with
  | .neutral a => some ⟨view,rd.1,rd.2,g,_,a,read⟩
  | _ => none

def Plan.pairCapture {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) : StockReadyAll.Env k C (lex1 site F p) :=
  .cons (.posOut (.neutral x.actual)) x.env

def Plan.fieldsCapture {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) : StockReadyAll.Env k (live C x.port p) (lex2 site F p) :=
  .cons (.neutral ⟨0,rfl⟩) (.cons (.neutral ⟨1,rfl⟩)
    (((x.pairCapture.lift (livePair C x.port p)).lift (liveRight C x.port p)).lift (liveLeft C x.port p)))

def Plan.finalCapture {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) : StockReadyAll.Env k (live C x.port p) (lex3 site F p) :=
  .cons (.negOut (.neutral (p.read C x.port).2)) x.fieldsCapture

def Plan.selected {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) : StockLazyRouteEnv.AtSource R k (live C x.port p) :=
  ⟨x.body.canonical,x.body.h,x.finalCapture.pull x.body.pull⟩

def partT {k : Nat} {F : Frame} {site : Site} {p : Field}
    (K : StockReadyAll.SourceTree k (lex3 site F p)) :
    StockReadyAll.SourceTree k (lex2 site F p) := by
  cases p with
  | left x y => exact .notT _ _ ⟨0,rfl⟩ K
  | right x y => exact .notT _ _ ⟨1,rfl⟩ K

def Plan.partAnd {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (_x : Plan R k C F site p) (K : StockReadyAll.SourceTree k (lex3 site F p)) :
    StockReadyAll.SourceTree k (lex1 site F p) :=
  .andT p.A p.B _ _ ⟨0,rfl⟩ (partT K)

def Plan.splitValue {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) (K : StockReadyAll.SourceTree k (lex3 site F p)) :
    StockReadyAll.Value k C (neg p.pair) := .split (partT K) x.pairCapture

def Plan.firstPlay {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) (K : StockReadyAll.SourceTree k (lex3 site F p)) :
    StockReadyAll.Cmd k C :=
  .play (.posOut (.neutral x.actual)) (x.splitValue K) (.nil p.pair)

def Plan.resumePair {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) (K : StockReadyAll.SourceTree k (lex3 site F p)) :
    StockReadyAll.Cmd k (livePair C x.port p::C) :=
  .play (.neutral ⟨0,rfl⟩) ((StockReadyAll.Value.castN (.nil p.pair) (x.splitValue K)).lift _) (.nil p.pair)

theorem Plan.originalNotF {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) (K : StockReadyAll.SourceTree k (lex3 site F p)) :
    StockReadyAll.step (.exec (.notF p.pair _ x.original (x.partAnd K)) x.env) =
    .go (.exec (x.partAnd K) x.pairCapture) := by
  change StockReadyAll.Action.go (.exec (x.partAnd K) (.cons (.posOut (x.env.read x.original)) x.env)) = _
  rw [x.held]
  rfl

theorem Plan.originalAndT {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) (K : StockReadyAll.SourceTree k (lex3 site F p)) :
    StockReadyAll.step (.exec (x.partAnd K) x.pairCapture) = .go (x.firstPlay K) := rfl

theorem Plan.openPair {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) (K : StockReadyAll.SourceTree k (lex3 site F p)) :
    let prep : StockReadyAll.Cmd k C :=
      .play (.deny (.castN (.nil p.pair) (x.splitValue K))) (.neutral x.actual) (.nil (E.neg p.pair))
    StockReadyAll.step (x.firstPlay K) = .go prep ∧
    StockReadyAll.step prep =
       .notF p.pair (livePair C x.port p).role x.actual (x.resumePair K) := ⟨rfl,rfl⟩

theorem Plan.openFields {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) (K : StockReadyAll.SourceTree k (lex3 site F p)) :
    StockReadyAll.step (x.resumePair K) =
     .andT p.A p.B (liveLeft C x.port p).role (liveRight C x.port p).role
       ⟨0,rfl⟩ (.exec (partT K) x.fieldsCapture) := rfl

theorem Plan.useExactField {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) (K : StockReadyAll.SourceTree k (lex3 site F p)) :
    StockReadyAll.step (.exec (partT K) x.fieldsCapture) =
      .go (.exec K x.finalCapture) := by cases p <;> rfl

theorem Plan.noBadNeutral {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) : StockArithmeticTerminal.badRoof (bracket C) ≠ true := by
  intro h
  have e := StockArithmeticTerminal.badNegative h x.actual.mem
  change false = true at e
  contradiction


structure Compiled (R : Root) (k : Nat) (C F : Frame) (site : Site) where
  field : Field
  plan : Plan R k C F site field

def authoredField {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) : Option Field :=
  let tr := form (nominal u.source.cursor.binders)
  match u.source.cursor.proof,u.source.header.suc.head? with
  | .orR1 ..,some (.or a b) => some (.left (tr a) (.neg (tr b)))
  | .orR2 ..,some (.or a b) => some (.right (.neg (tr a)) (tr b))
  | .impR ..,some (.imp a b) => some (.right (tr a) (tr b))
  | _,_ => none

def fromHead {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    (h : SealedHead R k F u) (e : StockReadyAll.Env k C F) :
    Option (Compiled R k C F u.source.path) := do
  let field ← authoredField u
  let ⟨w,r⟩ ← h.suspended.choose 0
  let focus := w.reads.head?.bind StockCanonicalArc.Hop.principal
  if exactOps : w.reads = hops field focus then
    let state ← compile r e field focus exactOps
    pure ⟨field,state⟩
  else none

inductive Phase where
  | source | pairStored | pairPlay | prepared | pairOpen | fieldsOpen
  deriving DecidableEq, Repr

def debt : Phase → Nat
  | .source => 6
  | .pairStored => 5
  | .pairPlay => 4
  | .prepared => 3
  | .pairOpen => 2
  | .fieldsOpen => 1

/-- The source view does not materialize during this finite contour.
Only its exactly installed final capture is returned at the last edge. -/
def advance {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) :
    Phase → Phase ⊕ StockLazyRouteEnv.AtSource R k (live C x.port p)
  | .source => .inl .pairStored
  | .pairStored => .inl .pairPlay
  | .pairPlay => .inl .prepared
  | .prepared => .inl .pairOpen
  | .pairOpen => .inl .fieldsOpen
  | .fieldsOpen => .inr x.selected

theorem exactDebt {R : Root} {k : Nat} {C F : Frame} {site : Site} {p : Field}
    (x : Plan R k C F site p) (q : Phase) :
    match advance x q with
    | .inl p => debt p + 1 = debt q
    | .inr y => debt q = 1 ∧ y.h.source = x.body.h.source := by
  cases q <;> simp [advance,debt,Plan.selected]

namespace Smoke
open StockLazyLogicalPlan.Smoke

def orRoot (side : Bool) : Root :=
  ⟨base,if side then .orR2 A idA else .orR1 A idA⟩
def orHdr : Z3Source.Seq := ⟨[A],[.or A A]⟩
def orH (side : Bool) := rootHandle (orRoot side) orHdr (by cases side <;> rfl) (by cases side <;> decide)

def observed {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) : Option (Site × Nat × Nat) := do
  let source ← prepare h
  let p ← fromHead source (StockReadyAll.Env.seed _)
  pure (p.plan.selected.h.source.path,p.field.slot,p.plan.actual.slot)

set_option maxHeartbeats 1200000 in
theorem exactLeft : observed (orH false) = some ([0],0,3) := by decide
set_option maxHeartbeats 1200000 in
theorem exactRight : observed (orH true) = some ([0],1,3) := by decide
set_option maxHeartbeats 1200000 in
theorem exactImp : observed impRH = some ([0],1,2) := by decide

end Smoke

#print axioms compile
#print axioms Plan.useExactField
end StockLazyPosShell
