import TMLib.Generic.Core

namespace TMLib.Generic.Parse

/-! Checked compact tables: an explicit founder, indexed equal-width rows,
multi-symbol arms, and an independent marked-arm TSV. No omitted
cell, bad destination, or invalid move is silently turned into a hole. -/

def trim (s : String) : String := s.trimAscii.toString

def fields (s : String) : List String :=
  ((s.replace "\t" " ").splitOn " ").filter (fun x => !x.isEmpty)

def nat (what s : String) : Except String Nat :=
  match s.toNat? with
  | some i => .ok i
  | none => .error s!"{what}: expected a natural number, got {s}"

def index (what : String) (bound value : Nat) : Except String (Fin bound) :=
  if h : value < bound then .ok ⟨value,h⟩
  else .error s!"{what}: {value} outside 0..{bound}"

def vector (what : String) (size : Nat) (xs : List α) : Except String (Vector α size) :=
  let a := xs.toArray
  if h : a.size = size then .ok ⟨a,h⟩
  else .error s!"{what}: expected {size} columns, got {a.size}"

def marks (s : String) : Except String (List (Nat × Nat)) := do
  let lines := (s.splitOn "\n").map trim
  let lines := lines.filter fun x => !x.isEmpty
  match lines with
  | [] => throw "event sidecar missing state/read/label header"
  | head :: tail =>
    if head != "state\tread\tlabel" then
      throw "event sidecar header must be state<TAB>read<TAB>label"
    let mut seen : List (Nat × Nat) := []
    for line in tail do
      match line.splitOn "\t" with
      | [q,g,"beep"] =>
        let k ← (fun q g => (q,g)) <$> nat "event state" q <*> nat "event symbol" g
        if k ∈ seen then throw s!"duplicate event {repr k}"
        seen := k :: seen
      | _ => throw s!"bad event row: {line}"
    pure seen

def action {Move : Type} (move : Char → Option Move) (n ink : Nat)
    (mark : Bool) (tok : String) : Except String (Option (Arm n ink Move)) := do
  if tok == "---" then
    if mark then throw "an undefined slot cannot be marked"
    return none
  let (digits,suffix) := tok.toList.span Char.isDigit
  match suffix with
  | [] => throw s!"action missing direction or successor: {tok}"
  | d :: rest =>
    let v ← nat "write symbol" (String.ofList digits)
    let w ← index "write symbol" ink v
    let dir ← match move d with
      | some d => pure d
      | none => throw s!"unknown move {d} in {tok}"
    let target := String.ofList rest
    let next ← if target == "H" || target == "Z" then pure none
                else some <$> (nat "successor" target >>= index "successor" n)
    pure (some ⟨w,dir,next,mark⟩)

structure Loaded (Cell Move : Type) where
  states : Nat
  inks : Nat
  machine : Machine states inks Cell Move

/-- Validate every reference, row width, and event before constructing a
finite indexed transition function; there is no fallback indexing.
The checked sidecar, not the syntax adapter, owns the mark bit of every arm. -/
def loadWith (geom : Geometry Cell Move) (splitRow : String → List String)
    (parseArm : (states inks : Nat) → String → Except String (Option (Arm states inks Move)))
    (head : Cell) (blank : Nat) (table sidecar : String) : Except String (Loaded Cell Move) := do
  let ts := (table.splitOn "\n").filter fun s => !(trim s).isEmpty
  let (header, rows) ← match ts with
    | header :: first :: rest => pure (header, first :: rest)
    | _ => throw "table needs an entry and at least one row"
  let founder ← match (trim header).splitOn "=" with
    | ["entry", i] => nat "entry" i
    | _ => throw "first line must be entry=n"
  let n := rows.length
  let inks := (splitRow (rows.headD "")).length - 1
  if inks == 0 then throw "table needs at least one symbol"
  let q0 ← index "entry" n founder
  let sym0 ← index "blank" inks blank
  let ms ← marks sidecar
  for (q,g) in ms do
    let _ ← index "event state" n q
    let _ ← index "event symbol" inks g
  let verified ← rows.zipIdx.mapM fun (row,j) => do
    match splitRow row with
    | [] => throw s!"empty row at state {j}"
    | control :: slots =>
      let qi ← nat "row index" control
      if qi != j then throw s!"expected row {j}, got {qi}"
      let row ← slots.zipIdx.mapM fun (tok,g) => do
        let supplied ← (parseArm n inks tok).mapError (fun msg => s!"row {j} read {g}: {msg}")
        let marked := decide ((j,g) ∈ ms)
        match supplied with
        | some a => pure (some { a with marked := marked })
        | none =>
          if marked then throw s!"row {j} read {g}: an undefined slot cannot be marked"
          pure none
      vector s!"row {j}" inks row
  let dense ← vector "table" n verified
  pure ⟨n,inks,⟨geom,fun q s => dense[q][s],q0,sym0,head⟩⟩

def load (geom : Geometry Cell Move) (parseMove : Char → Option Move)
    (head : Cell) (blank : Nat) (table sidecar : String) : Except String (Loaded Cell Move) :=
  loadWith geom (fields ∘ trim) (fun n ink => action parseMove n ink false) head blank table sidecar

def lineMove : Char → Option Geometry.LR
  | 'L' => some .left
  | 'R' => some .right
  | _ => none

def cardinalMove : Char → Option (Sum Geometry.LR Geometry.LR)
  | 'W' => some (.inl .left)
  | 'E' => some (.inl .right)
  | 'S' => some (.inr .left)
  | 'N' => some (.inr .right)
  | _ => none

end TMLib.Generic.Parse
