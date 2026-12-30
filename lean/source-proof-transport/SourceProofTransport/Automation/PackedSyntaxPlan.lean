import SourceProofTransport.Automation.PackedPfPlan

/-!
Generalized typed packed-recursion plan for Pf, Tm, Fm and CheckData.
The source constructor fields are read from the actual Lean inductive. An
encoding can order its tags differently from the inductive's constructor
order; CheckData uses the independently specified checkWord order 430..438.
The supplied order is checked to be a complete permutation. Every generated
field projection and every dispatch equation is STILL a real Lean proof goal
using the original code word, not inferred from this metadata.
-/
set_option autoImplicit false

namespace SourceProofTransport.Automation.PackedSyntaxPlan
open Lean Elab Command

inductive Family where
  | pf | tm | fm | checkData | line | tree
  deriving BEq, DecidableEq, Repr

structure Config where
  type : Name
  syntaxName : String
  taskName : String
  encoderSimp : String
  qualify : String
  offset : Nat := 0
  tagOrder : Option (List String) := none
  deriving Repr

def Family.config : Family → Config
  | .pf => ⟨``Z3Source.Pf, "Pf", "Static.Task", "proof,source_node", "Static.", 0, none⟩
  | .tm => ⟨``Z3Source.Tm, "Tm", "Task", "SourceCodes.term,source_node", "", 0, none⟩
  | .fm => ⟨``Z3Source.Fm, "Fm", "Task", "SourceCodes.form,source_node", "", 0, none⟩
  -- The declaration is in the actual CheckPaint provider of the caller,
  -- not a dependency of this general metadata helper.
  | .checkData =>
    ⟨`StockIndexedSponsorCheckPaint.CheckData, "CheckData", "Static.Task", "checkWord", "Static.", 430,
      some ["ret","zero","lam","call","bind","gen","spec","succ","recN"]⟩

  | .line => ⟨`RichGentzen.Line, "Line", "Task", "lineCode", "", 0, none⟩
  | .tree => ⟨`RichGentzen.Tree, "Tree", "Task", "treeCode", "", 0, none⟩

def typeNames : List Name :=
  [``Z3Source.Pf, ``Z3Source.Fm, ``Z3Source.Tm, ``Z3Source.NumTm, ``Nat,
    ``Z3Source.SortTy, ``Z3Source.Seq, ``Z3Source.PAAxiom, `Aperture.Tier.Ty,
    `StockIndexedSponsorCheckPaint.CheckData, `RichGentzen.E, `RichGentzen.Line, `RichGentzen.Tree]

def readFields (target : Name) : Expr → Except String (List Name)
  | .forallE _ (.const n []) rest _ => do
    unless typeNames.contains n do throw s!"Unsupported packed field: {n}"
    return n :: (← readFields target rest)
  | .const n [] => if n == target then pure [] else throw "Wrong constructor result"
  | _ => throw "Unsupported dependent or nested recursive field"

structure Row where
  name : String
  fields : List Name
  deriving DecidableEq, Repr

/-- Exact permutation, not a lookup that silently ignores unknown or repeated
constructors. Stored numerical rule tags follow this list's indices. -/
def reorder (rows : List Row) (names : List String) : Except String (List Row) := do
  unless names.length == rows.length && names.eraseDups.length == rows.length do
    throw "Missing or duplicate encoded constructor"
  names.mapM fun name =>
    match rows.find? (fun r => r.name == name) with
    | some r => pure r
    | none => throw s!"Unknown encoded constructor: {name}"

def actualRows (cfg : Config) : CommandElabM (List Row) := do
  let iv ← getConstInfoInduct cfg.type
  unless iv.numParams == 0 && iv.numIndices == 0 && iv.numNested == 0 do
    throwError "Expected an unindexed direct inductive"
  let rs ← iv.ctors.mapM fun name => do
    let ci ← getConstInfoCtor name
    let fs ← match readFields cfg.type ci.type with
      | .ok fs => pure fs
      | .error e => throwError "constructor {name}: {e}"
    unless fs.length == ci.numFields && decide (fs.length ≤ 4) do
      throwError "Unsupported constructor arity: {name}"
    pure ({ name := name.getString!, fields := fs } : Row)
  match cfg.tagOrder with
  | none => return rs
  | some names =>
    match reorder rs names with
    | .ok ordered => return ordered
    | .error e => throwError "Encoding tag roster: {e}"

def vars (r : Row) : List String := ["a","b","c","d"].take r.fields.length
def subvars (cfg : Config) (r : Row) : List String :=
  (r.fields.zip (vars r)).filterMap fun (f,v) => if f == cfg.type then some v else none

def totalFields (rs : List Row) : Nat := rs.foldl (fun k r => k+r.fields.length) 0
def totalSubcalls (cfg : Config) (rs : List Row) : Nat :=
  rs.foldl (fun k r => k+(subvars cfg r).length) 0

def fieldDeclaration (cfg : Config) (r : Row) : String :=
  let vs := vars r
  let binders := String.intercalate "" ((r.fields.zip vs).map fun (f,v) =>
    " {" ++ v ++ " : X → " ++ f.getString! ++ "}")
  let args := ["Rep u j"] ++ vs.map (fun v => "Rep u " ++ v) ++
    (subvars cfg r).map (fun v => "Sub f u r " ++ v)
  let expr := String.intercalate " " ([cfg.syntaxName ++ "." ++ r.name] ++ vs.map (fun v => "(" ++ v ++ " x)"))
  "  " ++ r.name ++ "Case : ∀ {X : Type} {u : X → Nat} {r : X → Nat → Nat → Prop} {j : X → J}"
    ++ binders ++ ",\n    " ++ String.intercalate " → " args ++
    " →\n    " ++ cfg.taskName ++ " u r (fun x => f (" ++ expr ++ ") (j x))\n"

def caseDeclaration (cfg : Config) (r : Row) : String :=
  let vs := vars r
  let ts := r.fields.map Name.getString!
  let ps := (List.range ts.length).map PackedPfPlan.fieldPath
  let sub := subvars cfg r
  let expr := String.intercalate " " ([cfg.syntaxName ++ "." ++ r.name] ++ ps)
  let extracts := String.intercalate "" (vs.zipIdx.map fun (v,i) =>
    "  have " ++ v ++ " := Rep.extract z.first.out " ++ toString (i+1) ++ " (fun x => " ++
    PackedPfPlan.fieldPath i ++ ") (by intro x; simp [q,shape," ++ cfg.encoderSimp ++ ",inspectNode] <;> rfl)\n")
  let calls := String.intercalate "" (sub.map fun v =>
    "  · refine subcall z.second " ++ v ++ " ?_\n    intro x\n    rw [shape,shape," ++
    cfg.encoderSimp ++ "]\n    apply word_child\n    simp\n")
  "def " ++ r.name ++ "Case (op : Rules f) :\n    let q := fun x : " ++
    String.intercalate " × " (ts ++ ["J"]) ++ " => (" ++ expr ++ "," ++ PackedPfPlan.path ts.length ++
    ")\n    " ++ cfg.taskName ++ " (fun x => code (q x)) (fun x => rel f (q x)) (fun x => result f (q x)) := by\n" ++
    "  intro q\n  let z := Rep.ofInput q\n" ++ extracts ++ "  " ++
    (if sub.isEmpty then "exact" else "refine") ++ " op." ++ r.name ++ "Case z.second" ++
    String.intercalate "" (vs.map (fun v => " " ++ v)) ++
    String.intercalate "" (List.replicate sub.length " ?_") ++ "\n" ++ calls

def runDeclaration (cfg : Config) (rs : List Row) : String :=
  let choices := String.intercalate ",\n    " (rs.map (fun r => "(" ++ r.name ++ "Case op).box"))
  let cases := String.intercalate "" (rs.zipIdx.map fun (r,i) =>
    let vs := vars r
    let tup := if vs.isEmpty then "j" else "(" ++ String.intercalate "," (vs ++ ["j"]) ++ ")"
    "  case " ++ r.name ++ String.intercalate "" (vs.map (fun v => " " ++ v)) ++
      " =>\n    exact dispatch_hit (i:=" ++ toString i ++ ") (by readKind) rfl ((" ++
      r.name ++ "Case op).holds " ++ tup ++ ")\n")
  let tagTerm := if cfg.offset == 0 then "readTag (left (.proj 0))" else
    "sub (readTag (left (.proj 0))) (constant " ++ toString cfg.offset ++ ")"
  "def run (op : Rules f) : Rep code (result f) := by\n  let choices := [" ++ choices ++
    "]\n  refine combine rank (result f) (Rep.ofInput (id : " ++ cfg.syntaxName ++ " × J → " ++
    cfg.syntaxName ++ " × J)).first.out\n    (" ++ cfg.qualify ++ "branch (" ++ cfg.qualify ++
    "dispatch (" ++ tagTerm ++ ") choices) ?_)\n  rintro ⟨a,j⟩\n  cases a\n" ++ cases

def commands (cfg : Config) (rs : List Row) : List String :=
  ("structure Rules (f : " ++ cfg.syntaxName ++ " → J → B) where\n" ++
    String.intercalate "" (rs.map (fieldDeclaration cfg))) :: rs.map (caseDeclaration cfg)

def familyOf (n : String) : Option Family :=
  match n with
  | "Pf" => some .pf | "Tm" => some .tm | "Fm" => some .fm
  | "CheckData" => some .checkData | "Line" => some .line | "Tree" => some .tree | _ => none

elab "check_packed_syntax_plan_shape " arg:ident : command => do
  let some fam := familyOf arg.getId.getString! | throwError "Unknown packed syntax family"
  let cfg := fam.config
  let rs ← actualRows cfg
  let expected : Nat × Nat × Nat := match fam with
    | .pf => (29,58,25)
    | .tm => (2,3,0)
    | .fm => (9,17,9)
    | .checkData => (9,25,5)
    | .tree => (12,32,9)
    | .line => (12,20,9)
  unless (rs.length,totalFields rs,totalSubcalls cfg rs) == expected do
    throwError "Actual constructor shape differs from expected source contract"
  for c in commands cfg rs do
    match Parser.runParserCategory (← getEnv) `command c with
    | .ok _ => pure ()
    | .error e => throwError "Generated declaration shape failed to parse: {e}"
  logInfo m!"{cfg.syntaxName}: {rs.length} constructors, {totalFields rs} projections, {totalSubcalls cfg rs} strict subcalls"

elab "declare_packed_syntax_plan " arg:ident : command => do
  let some fam := familyOf arg.getId.getString! | throwError "Unknown packed syntax family"
  let cfg := fam.config
  let rs ← actualRows cfg
  for c in commands cfg rs do PackedPfPlan.emit c
  PackedPfPlan.emit (runDeclaration cfg rs)

end SourceProofTransport.Automation.PackedSyntaxPlan
