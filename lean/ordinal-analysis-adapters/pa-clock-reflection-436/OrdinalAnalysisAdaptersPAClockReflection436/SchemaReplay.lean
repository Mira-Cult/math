import OrdinalAnalysisAdaptersPAClockReflection436.SchemaExists
import L2Logic.PAReplay.PAErasure
import Lean

/-! A small proof-term replayer. Only the explicit checked constructor
mapping changes. Every transformed theorem/definition is independently
submitted to the Lean kernel; no new axioms or opaque assumptions are
created. A reference to arithComp or an unmapped elimination of the old
proof calculus halts the replay. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Schematic.Replay
open Lean Elab Command

abbrev Cache := NameMap Name
abbrev ReplayM := StateT Cache CoreM

def ctorNames : List String := ["k1","k2","k3","all0Dist","all0Vacuous","all0Elim","all1Dist","all1Vacuous","all1Elim","eqRefl","eqSubst","pa1","pa2","pa3","pa4","pa5","pa6","ltZero","ltSucc","ind"]
def derivesNames : List String := ["ax","extra","mp","gen0","gen1"]

def baseMap : Cache := Id.run do
  let mut m : Cache := {}
  m := m.insert `L2Logic.ACA0.Axiom `PALogic.Schematic.Exists.Axiom
  m := m.insert `L2Logic.ACA0.Derives `PALogic.Schematic.Exists.Derives
  for a in ctorNames do
    m := m.insert (Name.str `L2Logic.ACA0.Axiom a) (Name.str `PALogic.Schematic.Exists.Axiom a)
  for a in derivesNames do
    m := m.insert (Name.str `L2Logic.ACA0.Derives a) (Name.str `PALogic.Schematic.Exists.Derives a)
  return m

partial def rewriteNames (m : Cache) (e : Expr) : Expr :=
  e.replace fun x => match x with
  | .const n us => match m.find? n with
      | some k => if k==n then none else some (.const k us)
      | none => none
  | .proj n i b => match m.find? n with
      | some k => if k==n then none else some (.proj k i (rewriteNames m b))
      | none => none
  | _ => none

def visitName (n : Name) : Bool :=
  (`L2Logic).isPrefixOf n || (`_private).isPrefixOf n

def replayName (n : Name) : Name := `SchemaProofReplay ++ n

partial def specialize (n : Name) : ReplayM Name := do
  if let some found := (←get).find? n then return found
  if n == `L2Logic.ACA0.Axiom.arithComp then
    throwError "schema proof replay encountered actual arithmetical comprehension {n}"
  if !visitName n then return n
  let env ← getEnv
  let some info := env.find? n | throwError "missing source constant {n}"
  -- Mark first, permitting traversal of irrelevant mutual data types. If
  -- a genuine transformed cycle remained, the kernel below rejects it.
  modify fun m=>m.insert n n
  -- The proof development uses a few structures whose fields are proof
  -- judgments. A structure declaration is replayed with all its constructor
  -- types, and the kernel computes the associated recursor.
  match info with
  | .inductInfo v =>
    let ctors ← v.ctors.mapM fun c => do
      let some (.ctorInfo cv) := env.find? c | throwError "missing constructor {c}"
      modify fun m=>m.insert c c
      return cv
    let ds := v.type.getUsedConstants ++ (ctors.foldl (fun a c=>a++c.type.getUsedConstants) #[])
    for d in ds do let _ ← specialize d
    let m ← get
    if rewriteNames m v.type == v.type && ctors.all (fun c=>rewriteNames m c.type==c.type) then return n
    if v.all != [n] || v.numNested != 0 || v.isUnsafe then
      throwError "unsupported proof-relevant inductive group {n}"
    let dst := replayName n
    modify fun m=>m.insert n dst
    for c in ctors do modify fun m=>m.insert c.name (replayName c.name)
    let m ← get
    if !(←getEnv).contains dst then
      addDecl (.inductDecl v.levelParams v.numParams [{ name := dst, type := rewriteNames m v.type, ctors := ctors.map (fun c=>({ name := replayName c.name, type := rewriteNames m c.type }:Constructor)) }] false)
    return dst
  | .ctorInfo v =>
    let dst ← specialize v.induct
    if dst==v.induct then return n
    let newName := replayName n
    modify fun m=>m.insert n newName
    return newName
  | .recInfo v =>
    let owner := v.getMajorInduct
    let dst ← specialize owner
    if dst==owner then return n
    let newName:=replayName n
    if !(←getEnv).contains newName then throwError "unmapped proof-relevant recursor {n}"
    modify fun m=>m.insert n newName
    return newName
  | _ => pure ()
  let srcType := info.type
  let value := info.value? true
  let deps := srcType.getUsedConstants ++ (value.map Expr.getUsedConstants).getD #[]
  for d in deps do
    let _ ← specialize d
  let m ← get
  let ty := rewriteNames m srcType
  let val' := value.map (rewriteNames m)
  if ty == srcType && val' == value then return n
  let dst := replayName n
  if (←getEnv).contains dst then
    modify fun m=>m.insert n dst
    return dst
  let some body := val' | throwError "unmapped proof-relevant primitive {n}"
  match info with
  | .thmInfo v =>
    addDecl (.thmDecl {name:=dst, levelParams:=v.levelParams, type:=ty, value:=body})
  | .defnInfo v =>
    if v.safety != .safe then throwError "unsafe source definition {n}"
    addDecl (.defnDecl { name := dst, levelParams := v.levelParams, type := ty, value := body, hints := .regular 1, safety := .safe })
  | .opaqueInfo v =>
    if v.isUnsafe then throwError "unsafe source opaque constant {n}"
    addDecl (.opaqueDecl {name:=dst,levelParams:=v.levelParams,type:=ty,value:=body,isUnsafe:=false})
  | _ => throwError "unsupported source constant {n}"
  modify fun m=>m.insert n dst
  return dst

elab "schema_replay " old:ident : command => do
  let n := old.getId
  let (dst,_m) ← liftCoreM ((specialize n).run baseMap)
  logInfo m!"Schema replay: {n} -> {dst}; replayed source dependencies"
end PALogic.Schematic.Replay
