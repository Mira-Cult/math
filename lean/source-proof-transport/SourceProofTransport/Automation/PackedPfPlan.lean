import Lean
import ArithmeticCalculus.Embedding

/-!
Typed packed proof-recursion schema. The effective constructor roster is read
from the kernel declaration Z3Source.Pf, not copied from proof scripts. Each
constructor field has a supported Pack type; precisely direct Pf fields incur
a recursive subcall. The generated declaration uses the original typed
Static.Task/Rep/Sub interface in the caller's namespace. Each field extraction,
strict source-word decrease, and dispatch tag equation is proved by ordinary
Lean elaboration of the generated goal.
-/
set_option autoImplicit false

namespace SourceProofTransport.Automation.PackedPfPlan
open Lean Elab Command

inductive Field where
  | formula | proof | number | sort | term | sequent | arithmetic
  deriving DecidableEq, BEq, Repr

def Field.typeName : Field → String
  | .formula => "Fm"
  | .proof => "Pf"
  | .number => "Nat"
  | .sort => "SortTy"
  | .term => "Tm"
  | .sequent => "Seq"
  | .arithmetic => "PAAxiom"

def Field.ofType : Name → Option Field
  | ``Z3Source.Fm => some .formula
  | ``Z3Source.Pf => some .proof
  | ``Nat => some .number
  | ``Z3Source.SortTy => some .sort
  | ``Z3Source.Tm => some .term
  | ``Z3Source.Seq => some .sequent
  | ``Z3Source.PAAxiom => some .arithmetic
  | _ => none

structure Rule where
  name : String
  tag : Nat
  fields : List Field
  deriving DecidableEq, Repr

/-- Restricted to unindexed Pf constructors with nondependent direct fields.
Changed syntax is rejected rather than accepted by dropping fields. -/
def readFields : Expr → Except String (List Field)
  | .forallE _ (.const n []) rest _ => do
    let some f := Field.ofType n | throw s!"Unsupported packed field: {n}"
    return f :: (← readFields rest)
  | .const ``Z3Source.Pf [] => pure []
  | _ => throw "Not an ordinary supported Pf constructor"

def validArity (declared : Nat) (fields : List Field) : Bool :=
  fields.length == declared && decide (fields.length ≤ 4)

def validTags (rs : List Rule) : Bool :=
  rs.zipIdx.all (fun (r,i) => r.tag == i)

def roster : CommandElabM (List Rule) := do
  let iv ← getConstInfoInduct ``Z3Source.Pf
  unless iv.numParams == 0 && iv.numIndices == 0 && iv.numNested == 0 do
    throwError "Packed Pf plan requires unindexed direct constructor fields"
  let rs ← iv.ctors.mapM fun name => do
    let ci ← getConstInfoCtor name
    let fs ← match readFields ci.type with
      | .ok fs => pure fs
      | .error e => throwError "constructor {name}: {e}"
    unless validArity ci.numFields fs do
      throwError "Unsupported constructor arity: {name}"
    pure ({ name := name.getString!, tag := ci.cidx, fields := fs } : Rule)
  unless rs.length == iv.numCtors do
    throwError "Incomplete constructor roster"
  unless validTags rs do
    throwError "Noncanonical constructor index"
  return rs

def vars (r : Rule) : List String := ["a","b","c","d"].take r.fields.length
def subvars (r : Rule) : List String :=
  (r.fields.zip (vars r)).filterMap fun (f,v) => if f == .proof then some v else none

def totalFields (rs : List Rule) : Nat := rs.foldl (fun k r => k+r.fields.length) 0
def totalSubcalls (rs : List Rule) : Nat := rs.foldl (fun k r => k+(subvars r).length) 0

def fieldDeclaration (r : Rule) : String :=
  let vs := vars r
  let binders := String.intercalate "" ((r.fields.zip vs).map fun (f,v) =>
    " {" ++ v ++ " : X → " ++ f.typeName ++ "}")
  let args := ["Rep u j"] ++ vs.map (fun v => "Rep u " ++ v) ++
    (subvars r).map (fun v => "Sub f u r " ++ v)
  let expr := String.intercalate " " (["Pf." ++ r.name] ++ vs.map (fun v => "(" ++ v ++ " x)"))
  "  " ++ r.name ++ "Case : ∀ {X : Type} {u : X → Nat} {r : X → Nat → Nat → Prop} {j : X → J}"
    ++ binders ++ ",\n    " ++ String.intercalate " → " args ++
    " →\n    Static.Task u r (fun x => f (" ++ expr ++ ") (j x))\n"

def path (i : Nat) : String := "x" ++ String.intercalate "" (List.replicate i ".2")
def fieldPath (i : Nat) : String := path i ++ ".1"

/-- Every explicit field and subcall obligation must close by normal Lean
proof checking; no metadata imports a claimed correctness result. -/
def caseDeclaration (r : Rule) : String :=
  let vs := vars r
  let ts := r.fields.map Field.typeName
  let ps := (List.range ts.length).map fieldPath
  let sub := subvars r
  let expr := String.intercalate " " (["Pf." ++ r.name] ++ ps)
  let extracts := String.intercalate "" (vs.zipIdx.map fun (v,i) =>
    "  have " ++ v ++ " := Rep.extract z.first.out " ++ toString (i+1) ++ " (fun x => " ++
    fieldPath i ++ ") (by intro x; simp [q,shape,proof,source_node,inspectNode] <;> rfl)\n")
  let calls := String.intercalate "" (sub.map fun v =>
    "  · refine subcall z.second " ++ v ++ " ?_\n    intro x\n    rw [shape,shape,proof,source_node]\n    apply word_child\n    simp\n")
  "def " ++ r.name ++ "Case (op : Rules f) :\n    let q := fun x : " ++
    String.intercalate " × " (ts ++ ["J"]) ++ " => (" ++ expr ++ "," ++ path ts.length ++
    ")\n    Static.Task (fun x => code (q x)) (fun x => rel f (q x)) (fun x => result f (q x)) := by\n" ++
    "  intro q\n  let z := Rep.ofInput q\n" ++ extracts ++ "  " ++
    (if sub.isEmpty then "exact" else "refine") ++ " op." ++ r.name ++ "Case z.second" ++
    String.intercalate "" (vs.map (fun v => " " ++ v)) ++
    String.intercalate "" (List.replicate sub.length " ?_") ++ "\n" ++ calls

def runDeclaration (rs : List Rule) : String :=
  let choices := String.intercalate ",\n    " (rs.map (fun r => "(" ++ r.name ++ "Case op).box"))
  let cases := String.intercalate "" (rs.map fun r =>
    let vs := vars r
    let tup := if vs.isEmpty then "j" else "(" ++ String.intercalate "," (vs ++ ["j"]) ++ ")"
    "  case " ++ r.name ++ String.intercalate "" (vs.map (fun v => " " ++ v)) ++
      " =>\n    exact dispatch_hit (i:=" ++ toString r.tag ++ ") (by readKind) rfl ((" ++
      r.name ++ "Case op).holds " ++ tup ++ ")\n")
  "def run (op : Rules f) : Rep code (result f) := by\n  let choices := [" ++ choices ++
    "]\n  refine combine rank (result f) (Rep.ofInput (id : Pf × J → Pf × J)).first.out\n" ++
    "    (Static.branch (Static.dispatch (readTag (left (.proj 0))) choices) ?_)\n" ++
    "  rintro ⟨a,j⟩\n  cases a\n" ++ cases

def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok stx => elabCommand stx
  | .error e => throwError "Packed Pf plan parser failed: {e}"

/-- Shape canary needs only the actual source syntax provider. -/
elab "check_packed_pf_plan_shape" : command => do
  let rs ← roster
  unless rs.length == 29 && totalFields rs == 58 && totalSubcalls rs == 25 do
    throwError "Actual Pf roster changed: {repr rs}"
  let commands := ("structure Rules (f : Pf → J → B) where\n" ++
    String.intercalate "" (rs.map fieldDeclaration)) :: rs.map caseDeclaration
  for c in commands do
    match Parser.runParserCategory (← getEnv) `command c with
    | .ok _ => pure ()
    | .error e => throwError "Generated declaration shape failed to parse: {e}"
  logInfo "29 actual constructors; 58 typed field projections; 25 recursive subcalls; 30 generated declaration shapes parse"

/-- Invoke in the original packed-Pf recursion namespace after the original
typed Sub and subcall operations. The caller supplies the original local
readKind proof of the exact source-code tag equation. -/
elab "declare_packed_pf_plan" : command => do
  let rs ← roster
  emit ("structure Rules (f : Pf → J → B) where\n" ++ String.intercalate "" (rs.map fieldDeclaration))
  for r in rs do emit (caseDeclaration r)
  emit (runDeclaration rs)

end SourceProofTransport.Automation.PackedPfPlan
