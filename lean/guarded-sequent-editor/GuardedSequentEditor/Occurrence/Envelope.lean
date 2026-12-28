import GuardedSequentEditor.Occurrence.NominalShells

/-! Unrun independent request envelope for the six theory leaves. It
computes the original occurrence and literal aperture first; no subordinate
kit, proof artifact, or compiler build is used to recover that occurrence. -/
namespace StockTheoryLeafEnvelope
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockNominalShells (bracket exBody)

structure Root where
  context : Ctx
  original : Pf
  deriving DecidableEq, Repr

structure Binder where
  issuer : Site
  sort : SortTy
  nominal : Nat
  deriving DecidableEq, Repr

structure Cursor where
  ctx : Ctx
  sourcePath : Site
  targetPath : Site
  proof : Pf
  binders : List Binder

def nominal (bs : List Binder) : Names :=
  bs.foldl (fun ν b => StockNominalShells.push ν b.sort (.p b.sort.level b.nominal))
    RichGentzen.names

/-- Numeric names are reconstructed from the authored source ancestor
and its exact canonical pre-Fresh roof, not imported as an arbitrary Names
function or accepted from an answer. -/
def moveWith (sourceSeq : Unit → Option Seq) (N : Cursor) (arm : Nat) : Option Cursor := do
  let next := fun (p : Pf) (tail : Site) =>
    some ⟨N.ctx,N.sourcePath ++ [arm],N.targetPath ++ tail ++ [0],p,N.binders⟩
  match N.proof,arm with
  | .wkL _ p,0 | .wkR _ p,0 | .ctrL p,0 | .ctrR p,0
  | .unfocusL _ p,0 | .unfocusR _ p,0 => next p []
  | .cut _ l _,0 => next l [0]
  | .cut _ _ r,1 => next r [1]
  | .negL p,0 | .negR p,0 | .andL1 _ p,0 | .andL2 _ p,0 => next p [0]
  | .andR l _,0 => next l [0]
  | .andR _ r,1 => next r [1]
  | .impL l _,0 => next l [0,0]
  | .impL _ r,1 => next r [0,1,0]
  | .orL l _,0 => next l [0,0,0]
  | .orL _ r,1 => next r [0,1,0]
  | .impR p,0 | .orR1 _ p,0 | .orR2 _ p,0 => next p [0,0,0]
  | .allL _ _ _ p,0 => next p [0,0,1,0]
  | .exR _ _ _ p,0 => next p [0,0,0,1]
  | .allR s _ _ p,0 =>
    let q ← sourceSeq ()
    let n := bound (bracket (nominal N.binders) N.ctx q)
    return ⟨N.ctx.push s,N.sourcePath ++ [0],N.targetPath ++ [0,0,0,0,0],
      p,N.binders ++ [⟨N.sourcePath,s,n⟩]⟩
  | .exL s a _ p,0 =>
    let q ← sourceSeq ()
    let ν := nominal N.binders
    let U := E.all s.level (.neg (exBody s (form (RichGentzen.enter ν s) a)))
    let n := bound (neg U :: bracket ν N.ctx q)
    return ⟨N.ctx.push s,N.sourcePath ++ [0],N.targetPath ++ [0,0,0,0,0],
      p,N.binders ++ [⟨N.sourcePath,s,n⟩]⟩
  | _,_ => none

def move (N : Cursor) (arm : Nat) : Option Cursor :=
  moveWith (fun _ => infer N.ctx N.proof) N arm

def seek (R : Root) (p : Site) : Option Cursor := do
  let _ ← infer R.context R.original
  p.foldlM move ⟨R.context,[],[],R.original,[]⟩

inductive Rule where
  | comp (s : SortTy) (a : Fm)
  | ext (s : SortTy)
  | ind (a : Fm)
  | eqRefl (s : SortTy) (u : Tm)
  | eqSubst (s : SortTy) (u v : Tm) (a : Fm)
  | pa (ax : PAAxiom)
  deriving DecidableEq, Repr

def asRule : Pf → Option Rule
  | .comp s a => some (.comp s a)
  | .ext s => some (.ext s)
  | .ind a => some (.ind a)
  | .eqRefl s u => some (.eqRefl s u)
  | .eqSubst s u v a => some (.eqSubst s u v a)
  | .pa ax => some (.pa ax)
  | _ => none

inductive GuardSource where
  | root (s : SortTy) (originalIndex : Nat)
  | eigen (binder : Binder)
  deriving DecidableEq, Repr

def guardSource (s : SortTy) (i : Nat) (bs : List Binder) : GuardSource :=
  match bs with
  | [] => .root s i
  | h::rs =>
    if h.sort = s then
      if i = 0 then .eigen h else guardSource s (i-1) rs
    else guardSource s i rs
termination_by structural bs

inductive Purpose where
  | guard (s : SortTy) (index : Nat) (origin : GuardSource)
  | equalityInput
  | subjectInput
  | result
  deriving DecidableEq, Repr

inductive SourcePos where
  | guard (s : SortTy) (index : Nat)
  | left (index : Nat)
  | right (index : Nat)
  deriving DecidableEq, Repr

structure Port where
  index : Nat
  source : Purpose
  coordinate : SourcePos
  row : Signed
  deriving DecidableEq, Repr

structure Request where
  root : Root
  sourcePath : Site
  targetPath : Site
  scope : List Binder
  context : Ctx
  rule : Rule
  originalSequent : Seq
  ports : List Port
  target : Br
  deriving DecidableEq, Repr

def guardPorts (N : Cursor) : List Port :=
  let ν := nominal N.binders
  let keys := (List.range N.ctx.length).flatMap fun i =>
    let s := SortTy.ofLevel i
    (List.range (N.ctx.depth s)).map fun j => (s,j)
  (keys.zip (List.range keys.length)).map fun ((s,i),j) =>
    ⟨j,.guard s i (guardSource s i N.binders.reverse),.guard s i,pos (.guard s (ν s i))⟩

def reserveAt (R : Root) (path : Site) (N : Cursor) (q : Seq) : Option Request := do
  let k ← asRule N.proof
  let ν := nominal N.binders
  let gs := guardPorts N
  let n := gs.length
  let [output] := q.suc | none
  let out := neg (form ν output)
  let rows ← (match k,q.ant with
    | .eqSubst _ _ _ _,[eq,subject] =>
      some [⟨n,.equalityInput,.left 0,pos (form ν eq)⟩,
        ⟨n+1,.subjectInput,.left 1,pos (form ν subject)⟩,⟨n+2,.result,.right 0,out⟩]
    | .eqSubst _ _ _ _,_ => none
    | _,[] => some [⟨n,.result,.right 0,out⟩]
    | _,_ => none)
  let ports := gs ++ rows
  let C := bracket ν N.ctx q
  if ports.map Port.row = C ∧ ports.map Port.index = List.range C.length then
    some ⟨R,path,N.targetPath,N.binders,N.ctx,k,q,ports,C⟩
  else none

def reserve (R : Root) (path : Site) : Option Request := do
  let N ← seek R path
  let q ← infer N.ctx N.proof
  reserveAt R path N q

/-- Pin the syntax receipt before a provider is even mentioned. The proof
of equality is a static source fact, not a pre-existing dynamic permit. -/
structure Sealed (R : Root) (path : Site) where
  request : Request
  issued : reserve R path = some request

def «seal» (R : Root) (path : Site) : Option (Sealed R path) :=
  match h : reserve R path with
  | none => none
  | some r => some ⟨r,h⟩

structure Reply where
  request : Request
  proof : CutTree

abbrev Kit := Request → Option Reply

def accept {R : Root} {path : Site} (s : Sealed R path) (a : Reply) : Bool :=
  decide (a.request = s.request) && a.proof.audit s.request.context.length s.request.target

/-- Distinct proof phase: serve only a previously built source request. -/
def construct {R : Root} {path : Site} (s : Sealed R path) (kit : Kit) :
    Option Reply := do
  let a ← kit s.request
  if accept s a then some a else none

/-- At the actual subordinate target root, not at an independently valid
replacement proof. User-supplied request headers do not determine the
frontier or issuer. The optional full auditor supplies literal tree Eq. -/
def validate [DecidableEq CutTree] (R : Root) (path : Site) (targetHere : Site)
    (installed : CutTree) (kit : Kit) (claimed : Request) : Bool := Id.run do
  let some s := «seal» R path | return false
  if claimed ≠ s.request ∨ targetHere ≠ s.request.targetPath then return false
  if installed.audit s.request.context.length s.request.target = false then return false
  let some a := construct s kit | return false
  return decide (installed = a.proof)

/-- A logical adapter can compare its actual recursive cursor without
submitting an arbitrary nominal function or relabelling a returned reply. -/
def fitsCursor (N : Cursor) (r : Request) : Bool :=
  decide (N.sourcePath = r.sourcePath ∧ N.targetPath = r.targetPath ∧
    N.ctx = r.context ∧ N.binders = r.scope ∧
    asRule N.proof = some r.rule ∧ infer N.ctx N.proof = some r.originalSequent)

def compileHook (R : Root) (n : Cursor) (kit : Kit) : Option Reply := do
  let s ← «seal» R n.sourcePath
  if fitsCursor n s.request then construct s kit else none

def auditHook [DecidableEq CutTree] (R : Root) (n : Cursor) (kit : Kit)
    (installed : CutTree) (marked : Request) : Bool :=
  fitsCursor n marked && validate R n.sourcePath n.targetPath installed kit marked

end StockTheoryLeafEnvelope
