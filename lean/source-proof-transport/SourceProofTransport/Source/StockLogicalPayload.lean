import GuardedSequentEditor.Occurrence.NominalShells
import SourceProofTransport.Source.StockCanonicalSpec

/-! Unrun shared scoped payload and pure guard helper; no recursive proof compiler. -/
namespace StockLogicalInput23
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockLogicalBase (Arc Origin Side embed older keepL keepR contracted unfocused)
open StockNominalShells (bracket G0 G B allBody exBody)

structure Eigen where
  issuer : Site
  sort : SortTy
  label : Nat
  deriving DecidableEq, Repr

structure Frame where
  names : Names
  scope : List Eigen

def root : Frame := ⟨RichGentzen.names,[]⟩

def Frame.enter (F : Frame) (x : Eigen) : Frame :=
  ⟨StockNominalShells.push F.names x.sort (.p x.sort.level x.label), F.scope ++ [x]⟩

def child (path : Site) (n : Nat) : Site := path ++ [n]

structure GuardKey where
  sort : SortTy
  index : Nat
  deriving DecidableEq, Repr

def guardKeys (c : Ctx) : List GuardKey :=
  (List.range c.length).flatMap fun lev =>
    let t := SortTy.ofLevel lev
    (List.range (c.depth t)).map fun i => ⟨t,i⟩

def keyIndex (q : GuardKey) : List GuardKey → Option Nat
  | [] => none
  | h :: t => if q = h then some 0 else (keyIndex q t).map Nat.succ

inductive GuardOrigin where
  | old (key : GuardKey)
  | introAt (slot : Nat)
  deriving DecidableEq, Repr

structure GuardRoute where
  childKey : GuardKey
  origin : GuardOrigin
  deriving DecidableEq, Repr

def oldGuards (c : Ctx) : List GuardRoute :=
  (guardKeys c).map fun q => ⟨q,.old q⟩

def openedGuards (c : Ctx) (s : SortTy) (newGuardSlot : Nat) : List GuardRoute :=
  (guardKeys (c.push s)).map fun q =>
    if q.sort = s then
      if q.index = 0 then ⟨q,.introAt newGuardSlot⟩
      else ⟨q,.old ⟨q.sort,q.index-1⟩⟩
    else ⟨q,.old q⟩

structure ScopeArc where
  formArc : Arc
  guards : List GuardRoute
  childScope : List Eigen
  deriving DecidableEq, Repr

inductive WitnessRule where
  | allL | exR
  deriving DecidableEq, Repr

structure GuardRequest where
  rule : WitnessRule
  issuer : Site
  current : List Eigen
  context : Ctx
  sort : SortTy
  body : Fm
  witness : Tm
  object : E
  relativeGuardPath : Site
  goal : Br
  negative : E
  prefixLen : Nat
  deriving DecidableEq, Repr

inductive GuardBasis where
  | variable (key : GuardKey) (physical : Nat)
  | finiteNatKit
  deriving DecidableEq, Repr

structure GuardMark where
  request : GuardRequest
  basis : GuardBasis
  deriving DecidableEq, Repr

/-- A kit is external **proof data** for a local Number challenge on an
authored non-variable Nat term. Never called for variables or minting events. -/
abbrev NatKit := GuardRequest → Option CutTree

def noKit : NatKit := fun _ => none

def variableKey : Tm → Option GuardKey
  | .num (.var i) => some ⟨.nat,i⟩
  | .setVar elem i => some ⟨.set elem,i⟩
  | _ => none

def provideGuard (kit : NatKit) (r : GuardRequest) : Option (GuardBasis × CutTree) :=
  match variableKey r.witness with
  | some q => do
    let i ← keyIndex q (guardKeys r.context)
    let k := r.prefixLen+i
    if q.sort = r.sort ∧ r.goal[k]? = some (pos r.negative) then
      let p := embed (StockCanonicalSpec.identity r.negative r.goal)
      if p.check r.context.length r.goal then
        some (.variable q k,p)
      else none
    else none
  | none => do
    if r.sort = .nat then
      let p ← kit r
      if p.check r.context.length r.goal then
        some (.finiteNatKit,p)
      else none
    else none

inductive Head where
  | plain (rule : StockLogicalBase.Head)
  | allL | allR | exL | exR
  deriving DecidableEq, Repr

structure Mark where
  pfPath : Site
  targetPath : Site
  head : Head
  scope : List Eigen
  arcs : List ScopeArc
  guardJob : Option GuardMark
  deriving DecidableEq, Repr

def numRequest (F : Frame) (c : Ctx) (path : Site) (mode : WitnessRule)
    (sort : SortTy) (body : Fm) (witness : Tm) (value : E) (g : E)
    (leafPath : Site) (rows : Br) (C : Br) : GuardRequest :=
  ⟨mode,path,F.scope,c,sort,body,witness,value,leafPath,rows ++ C,g,rows.length⟩


end StockLogicalInput23
