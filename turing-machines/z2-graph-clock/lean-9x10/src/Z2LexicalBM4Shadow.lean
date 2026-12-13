import Init

/-! Local, arithmetic-only BM4 geometry for a lexical proof shadow.
It verifies finite exact expansion paths and deterministic route witnesses.
It does not implement logical state, prove BM4 well-founded, or claim that
every rectangular matrix is reachable from a seed. -/

namespace Z2LexicalBM4Shadow

abbrev Matrix := List (List Nat)

def entry (a : Matrix) (col row : Nat) : Option Nat :=
  a[col]?.bind fun xs => xs[row]?

def digit (a : Matrix) (col row : Nat) : Nat := (entry a col row).getD 0

def greatestBelow (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n+1 => if p n then some n else greatestBelow p n

def ancestors (p : Nat → Option Nat) (x : Nat) : Nat → List Nat
  | 0 => []
  | n+1 =>
    match p x with
    | none => []
    | some y => y :: ancestors p y n

def entryLt (a : Matrix) (k i z : Nat) : Bool :=
  match entry a i k, entry a z k with
  | some x, some y => decide (x < y)
  | _, _ => false

def parent (a : Matrix) : Nat → Nat → Option Nat
  | 0, z => if z < a.length then greatestBelow (fun i => entryLt a 0 i z) z else none
  | k+1, z =>
    if z < a.length then
      let xs := ancestors (parent a k) z z
      greatestBelow (fun i => xs.contains i && entryLt a (k+1) i z) z
    else none

def ancestor (a : Matrix) (k i z : Nat) : Bool :=
  (ancestors (parent a k) z z).contains i

def rectangular : Matrix → Bool
  | [] => true
  | a::as => as.all fun b => b.length == a.length

def supportHeight (xs : List Nat) : Nat :=
  (xs.zipIdx).foldl (fun h (x,k) => if x == 0 then h else k+1) 0

def trim (a : Matrix) : Matrix :=
  let h := a.foldl (fun acc col => max acc (supportHeight col)) 0
  a.map (·.take h)

def validMatrix (a : Matrix) : Bool := rectangular a && decide (trim a = a)

def seed (height : Nat) : Matrix := [List.replicate height 0, List.replicate height 1]

structure Pivot where
  row : Nat
  binder : Nat
  deriving DecidableEq, Repr

def topAt (a : Matrix) (z : Nat) : Option Pivot := do
  let col ← a[z]?
  let row ← greatestBelow (fun k => (parent a k z).isSome) col.length
  let binder ← parent a row z
  pure ⟨row,binder⟩

def block (xs : List α) (b z : Nat) : List α :=
  (xs.drop b).take (z-b)

def expand (a : Matrix) (n : Nat) : Matrix :=
  let z := a.length-1
  match topAt a z with
  | none => trim (a.take z)
  | some p =>
    let old := block a p.binder z
    let copies := (List.range (n+1)).flatMap fun j =>
      old.zipIdx.map fun (col,t) =>
        col.zipIdx.map fun (x,k) =>
          if k < p.row && (t == 0 || ancestor a k p.binder (p.binder+t)) then
            x + j * (digit a z k - digit a p.binder k)
          else x
    trim (a.take p.binder ++ copies)

def expandLabels (a : Matrix) (xs : List Nat) (n : Nat) : List Nat :=
  let z := a.length-1
  match topAt a z with
  | none => xs.take z
  | some p =>
    xs.take p.binder ++ (List.replicate (n+1) (block xs p.binder z)).flatten

/-- Replays only strict literal expansion steps at normalized endpoints. -/
def replay (a : Matrix) : List Nat → Option Matrix
  | [] => if validMatrix a then some a else none
  | n::ns =>
    let b := expand a n
    if validMatrix a && decide (a ≠ b) then replay b ns else none

inductive Path : Matrix → List Nat → Matrix → Prop
  | nil (ok : validMatrix a = true) : Path a [] a
  | step (ok : validMatrix a = true) (change : a ≠ expand a n)
      (tail : Path (expand a n) ns b) : Path a (n::ns) b

theorem replay_sound {a b : Matrix} {word : List Nat}
    (h : replay a word = some b) : Path a word b := by
  induction word generalizing a b with
  | nil =>
    by_cases ok : validMatrix a = true
    · have eq : a = b := Option.some.inj (by simpa [replay,ok] using h)
      subst b
      exact .nil ok
    · simp [replay,ok] at h
  | cons n rest ih =>
    simp [replay] at h
    exact .step h.1.1 h.1.2 (ih h.2)

theorem replay_complete (p : Path a word b) : replay a word = some b := by
  induction p with
  | nil ok => simp [replay, ok]
  | step ok change _ ih => simp [replay,ok,change,ih]

theorem Path.append (p : Path a first b) (q : Path b second c) :
    Path a (first ++ second) c := by
  induction p with
  | nil _ => exact q
  | step ok change _ ih => exact .step ok change (ih q)

/-- Numeric admission from a designated seed. Rectangular shape alone is
not such an admission. Consecutive certificate paths extend this witness. -/
def FromSeed (height : Nat) (a : Matrix) : Prop :=
  ∃ word, Path (seed height) word a

theorem FromSeed.extend (h : FromSeed height a) (p : Path a word b) :
    FromSeed height b := by
  obtain ⟨prior,r⟩ := h
  exact ⟨prior ++ word, r.append p⟩

structure Snap where
  matrix : Matrix
  active : Nat
  labels : List Nat
  deriving DecidableEq, Repr

def Snap.valid (s : Snap) : Bool :=
  validMatrix s.matrix && decide (s.active < s.matrix.length) &&
    decide (s.labels.length = s.matrix.length)

def Snap.prepare (s : Snap) : Snap :=
  ⟨trim (s.matrix.take (s.active+1)),s.active,s.labels.take (s.active+1)⟩

def Snap.trimWord (s : Snap) : List Nat :=
  List.replicate (s.matrix.length-(s.active+1)) 0

def Snap.expandAt (s : Snap) (n focus : Nat) : Snap :=
  ⟨expand s.matrix n,focus,expandLabels s.matrix s.labels n⟩

def require (b : Bool) : Option Unit := if b then some () else none

/-- Row alphabets use the original active prefix and are fixed for one
exposure.  The rank below counts smaller elements, independently of the
order in which eraseDups listed the distinct alphabet digits. -/
def alphabets (s : Snap) (row : Nat) : List (Nat × List Nat) :=
  ((List.range ((s.matrix.head?).map List.length |>.getD 0)).drop row).map fun k =>
    (k, (((List.range (s.active+1)).map fun i => digit s.matrix i k)).eraseDups)

def covered (alpha : List (Nat × List Nat)) (s : Snap) : Bool :=
  alpha.all fun (k,ds) => ds.contains (digit s.matrix s.active k)

def index (alpha : List (Nat × List Nat)) (s : Snap) : Nat :=
  alpha.foldl (fun acc (k,ds) =>
    acc * ds.length + ds.countP (· < digit s.matrix s.active k)) 0

structure Exposure where
  ready : Snap
  word : List Nat
  peels : Nat
  deriving DecidableEq, Repr

private def peelLoop (row binder : Nat) (alpha : List (Nat × List Nat)) :
    Nat → Snap → List Nat → Nat → Option Exposure
  | fuel, s, word, peels => do
    require (s.valid && covered alpha s && ancestor s.matrix row binder s.active)
    let p ← topAt s.matrix s.active
    if p = ⟨row,binder⟩ then
      pure ⟨s,word,peels⟩
    else
      match fuel with
      | 0 => none
      | fuel'+1 =>
        let t := s.expandAt 2 s.active
        let u := t.prepare
        require (t.valid && u.valid && decide (s.matrix ≠ t.matrix) &&
          covered alpha u && decide (index alpha u < index alpha s))
        peelLoop row binder alpha fuel' u (word ++ (2 :: t.trimWord)) (peels+1)

private theorem dropRequire {b : Bool} {f : Unit → Option α} {x : α}
    (ok : (require b).bind f = some x) : f () = some x := by
  cases b <;> simp [require] at ok
  exact ok

private theorem peelLoop_budget (row binder : Nat) (alpha : List (Nat × List Nat))
    (fuel : Nat) (s : Snap) (word : List Nat) (used : Nat) (e : Exposure)
    (ok : peelLoop row binder alpha fuel s word used = some e) :
    e.peels ≤ used+fuel := by
  induction fuel generalizing s word used with
  | zero =>
    unfold peelLoop at ok
    have h := dropRequire ok
    cases hp : topAt s.matrix s.active with
    | none => simp [hp] at h
    | some p =>
      by_cases hit : p = ⟨row,binder⟩
      · simp [hp,hit] at h
        subst e
        exact Nat.le_refl _
      · simp [hp,hit] at h
  | succ n ih =>
    unfold peelLoop at ok
    have h := dropRequire ok
    cases hp : topAt s.matrix s.active with
    | none => simp [hp] at h
    | some p =>
      by_cases hit : p = ⟨row,binder⟩
      · simp [hp,hit] at h
        subst e
        change used ≤ used+(n+1)
        omega
      · simp [hp,hit] at h
        have next := dropRequire h
        have bound := ih _ _ _ next
        omega

def expose (s : Snap) (row binder : Nat) : Option Exposure := do
  require s.valid
  let t := s.prepare
  let alpha := alphabets t row
  peelLoop row binder alpha (index alpha t) t s.trimWord 0

theorem expose_budget {s : Snap} {row binder : Nat} {e : Exposure}
    (ok : expose s row binder = some e) :
    e.peels ≤ index (alphabets s.prepare row) s.prepare := by
  unfold expose at ok
  have h := peelLoop_budget row binder (alphabets s.prepare row) _
    s.prepare s.trimWord 0 e (dropRequire ok)
  simpa using h

structure Move where
  oldActive : Nat
  pivot : Nat
  token : Nat
  deriving DecidableEq, Repr

def Move.delta (m : Move) : Nat := m.oldActive - m.pivot

def Move.copyCol (m : Move) (i : Nat) : Nat :=
  if i < m.pivot then i else i + m.delta

theorem Move.copyCol_strict (m : Move) {i j : Nat} (h : i < j) :
    m.copyCol i < m.copyCol j := by
  unfold Move.copyCol
  split <;> split <;> omega

def Move.newActive (m : Move) : Nat := m.copyCol m.token

/-- Keep the original prefix, then copy exactly the bad block from the old
prefix. Declarations above the *new* cursor remain if in that copied block.
Mapping of actual recipe captures is given explicitly, not silently omitted. -/
def Move.copyDirectory (m : Move) (rename : (Nat → Nat) → α → α)
    (xs : List (Nat × α)) : List (Nat × α) :=
  let old := xs.filter (fun x => x.1 < m.oldActive)
  let copied := old.filterMap fun (i,a) =>
    if m.pivot ≤ i then some (m.copyCol i, rename m.copyCol a) else none
  old ++ copied

/-- Caller supplies its finite full declaration bound, not just live slots. -/
def directoryValid (xs : List (Nat × α)) (lim : Nat) : Bool :=
  decide ((xs.map Prod.fst).Nodup) && xs.all (fun (i,_) => i < lim)

def Move.copyDirectoryChecked (m : Move) (rename : (Nat → Nat) → α → α)
    (xs : List (Nat × α)) (lim : Nat) : Option (List (Nat × α)) := do
  require (directoryValid xs lim &&
    decide (m.pivot < m.token ∧ m.token < m.oldActive))
  let ys := m.copyDirectory rename xs
  require (directoryValid ys (m.oldActive+m.delta))
  pure ys

inductive Op where
  | call (row binder grade : Nat)
  | reserve (row binder count floor directoryLimit : Nat)
  | unpack (row marker token grade : Nat)
  | install (row binder address : Nat)
  deriving DecidableEq, Repr

structure Cert where
  after : Snap
  word : List Nat
  peels : Nat
  reserved : List Nat
  move : Option Move
  deriving DecidableEq, Repr

def build (s : Snap) : Op → Option Cert
  | .call row b grade => do
    let e ← expose s row b
    let n := grade+2
    let w := e.ready.expandAt n e.ready.active
    require w.valid
    pure ⟨w,e.word ++ [n],e.peels,[],none⟩
  | .reserve row b count floor limit => do
    let e ← expose s row b
    let z := e.ready.active
    let off := max floor limit
    let n := off+2*count+2
    let step := z-b
    let slots := (List.range count).map (fun j => z+(off+j)*step)
    let w := e.ready.expandAt n (z+(off+count)*step)
    require (w.valid && slots.all (fun i => z ≤ i && floor ≤ i && limit ≤ i && i < w.active))
    pure ⟨w,e.word ++ [n],e.peels,slots,none⟩
  | .unpack row b u grade => do
    require (s.valid && ancestor s.matrix row b u && decide (u < s.active))
    let e ← expose s row b
    let m := Move.mk e.ready.active b u
    let n := grade+3
    let w := e.ready.expandAt n m.newActive
    require w.valid
    pure ⟨w,e.word ++ [n],e.peels,[],some m⟩
  | .install row binder address => do
    require (s.valid && ancestor s.matrix row binder s.active &&
      decide (s.active+1 < s.matrix.length))
    let t := s.expandAt 0 s.active
    let w := {t with labels := t.labels.set binder address}
    require w.valid
    pure ⟨w,[0],0,[],none⟩

def rows (a : Matrix) : Nat := (a.head?.map List.length).getD 0

def keptPrefix (old after : Snap) : Bool :=
  (List.range old.active).all fun i =>
    decide (old.labels[i]? = after.labels[i]?) &&
      (List.range (max (rows old.matrix) (rows after.matrix))).all fun k =>
        decide (parent old.matrix k i = parent after.matrix k i)

def incomingBelow (old after : Snap) (row dst : Nat) : Bool :=
  (List.range (min row (rows old.matrix))).all fun k =>
    (ancestors (parent old.matrix k) old.active old.active).all fun i =>
      ancestor after.matrix k i dst

def capturedAt (old after : Snap) (binder dst : Nat) : Bool :=
  (List.range (rows old.matrix)).all fun k =>
    (ancestors (parent old.matrix k) binder binder).all fun i =>
      ancestor after.matrix k i dst

def validChain (s : Snap) (row tip : Nat) (xs : List Nat) : Bool :=
  xs.all (fun i => ancestor s.matrix row i tip) &&
    xs.zipIdx.all (fun (i,k) =>
      (xs.drop (k+1)).all fun j => ancestor s.matrix row i j)

/-- Verify actual saved marks after a reserve.  The old active chain and
its selected last ancestor are caller data; geometry does not invent them. -/
def reserveFuelOK (old : Snap) (row binder : Nat) (chain : List Nat) (c : Cert) : Bool :=
  decide (chain.getLast? = some binder) && validChain old row old.active chain &&
    (c.after.active :: c.reserved).all (fun tip =>
      validChain c.after row tip chain.dropLast)

def relocatedPrefix (m : Move) (old after : Snap) : Bool :=
  (List.range old.active).all fun j =>
    decide (old.labels[j]? = after.labels[m.copyCol j]?) &&
      (List.range (rows old.matrix)).all fun k =>
        (ancestors (parent old.matrix k) j j).all fun i =>
          ancestor after.matrix k (m.copyCol i) (m.copyCol j)

def installKeeps (old after : Snap) (binder address : Nat) : Bool :=
  decide (after.active = old.active) &&
    decide (after.matrix.length+1 = old.matrix.length) &&
    decide (after.labels[binder]? = some address) &&
    (List.range (old.active+1)).all fun j =>
      (decide (j = binder) || decide (old.labels[j]? = after.labels[j]?)) &&
      (List.range (max (rows old.matrix) (rows after.matrix))).all fun k =>
        decide (parent old.matrix k j = parent after.matrix k j)

def fitsOp (s : Snap) (c : Cert) : Op → Bool
  | .call row b _ =>
      decide (c.after.active = s.active) && keptPrefix s c.after &&
        incomingBelow s c.after row c.after.active &&
        capturedAt s c.after b c.after.active
  | .reserve row b count _ _ =>
      keptPrefix s c.after && decide (s.active ≤ c.after.active) &&
        decide (c.reserved.length = count) &&
        (c.after.active :: c.reserved).all (fun tip =>
          incomingBelow s c.after row tip && capturedAt s c.after b tip) &&
        c.reserved.zipIdx.all (fun (i,k) =>
          (c.after.active :: c.reserved.drop (k+1)).all fun j =>
            (List.range row).all fun r => ancestor c.after.matrix r i j)
  | .unpack row marker token _ =>
    match c.move with
    | none => false
    | some m => decide (m = ⟨s.active,marker,token⟩) &&
        decide (m.newActive = c.after.active) && keptPrefix s c.after &&
        incomingBelow s c.after row c.after.active && relocatedPrefix m s c.after
  | .install _ b addr => installKeeps s c.after b addr

/-- Check *both* route/metadata identity and the separate strict raw path.
An old proof kernel still has to authenticate the operands and source roles
supplied to Op; this module accepts no typed proof or release authority. -/
def check (s : Snap) (op : Op) (c : Cert) : Bool :=
  decide (build s op = some c) &&
    (decide (replay s.matrix c.word = some c.after.matrix) &&
      (!c.word.isEmpty && fitsOp s c op))

structure Accepted (s : Snap) (op : Op) (c : Cert) : Prop where
  route : build s op = some c
  path : Path s.matrix c.word c.after.matrix
  nonempty : c.word.isEmpty = false
  transport : fitsOp s c op = true

theorem check_sound {s : Snap} {op : Op} {c : Cert} (h : check s op c = true) :
    Accepted s op c := by
  have outer := Bool.and_eq_true_iff.mp h
  have inner := Bool.and_eq_true_iff.mp outer.2
  have geom := Bool.and_eq_true_iff.mp inner.2
  have ne : c.word.isEmpty = false := by
    have ok := geom.1
    cases hword : c.word.isEmpty <;> simp_all
  exact ⟨of_decide_eq_true outer.1, replay_sound (of_decide_eq_true inner.1), ne, geom.2⟩


theorem check_complete {s : Snap} {op : Op} {c : Cert} (h : Accepted s op c) :
    check s op c = true := by
  simp [check,h.route,replay_complete h.path,h.nonempty,h.transport]

theorem Accepted.fromSeed (h : Accepted s op c) (start : FromSeed height s.matrix) :
    FromSeed height c.after.matrix := start.extend h.path

def certify (s : Snap) (op : Op) : Option {c : Cert // Accepted s op c} := do
  let c ← build s op
  if h : check s op c = true then
    pure ⟨c, check_sound h⟩
  else none

end Z2LexicalBM4Shadow
