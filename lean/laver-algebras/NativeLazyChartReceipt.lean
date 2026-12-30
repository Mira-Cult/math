import Std

namespace NativeLazyReceipt

/-- Actual finite binary terms; leaf is the old chart generator x. -/
inductive NTerm where
  | leaf
  | pair : NTerm → NTerm → NTerm
  deriving DecidableEq, Repr

def leaves : NTerm → Nat
  | .leaf => 1
  | .pair a b => leaves a + leaves b

def sectionMap (r : NTerm) : NTerm → NTerm
  | .leaf => r
  | .pair a b => .pair (sectionMap r a) (sectionMap r b)

def project (r : NTerm) (t : NTerm) : NTerm :=
  if t = r then .leaf else
    match t with
    | .leaf => .leaf
    | .pair a b => .pair (project r a) (project r b)
termination_by sizeOf t

def leftmost (r : NTerm) : NTerm → NTerm
  | .leaf => r
  | .pair a b => .pair (leftmost r a) b

structure Stage where
  chart : Nat
  reserve : NTerm
  deriving DecidableEq, Repr

inductive ChartDecl where
  | base
  | elem : Nat → NTerm → ChartDecl
  | union : List Stage → ChartDecl
  deriving DecidableEq, Repr

def selectStage (t : NTerm) : List Stage → Option Stage
  | [] => none
  | a :: as => if leaves t ≤ leaves a.reserve then some a else selectStage t as

/-- Finite local derivation only. There is deliberately no totality
    premise or inhabitant generator for all (C,t). -/
inductive Member (D : List ChartDecl) : Nat → NTerm → Bool → Prop where
  | base {c t} : D[c]? = some .base →
      Member D c t (decide (t = .leaf))
  | elem {c t old r b} : D[c]? = some (.elem old r) →
      Member D old (project r t) b → Member D c t b
  | union {c t stages a b} : D[c]? = some (.union stages) →
      selectStage t stages = some a →
      Member D a.chart t b → Member D c t b

inductive MemberCode where
  | base
  | elem : MemberCode → MemberCode
  | union : MemberCode → MemberCode
  deriving DecidableEq, Repr

/-- Explicit member receipt checking recurses on certificate code, not
    on a potentially infinite native chart. -/
def verifyMember (D : List ChartDecl) (c : Nat) (t : NTerm) (p : MemberCode) :
    Option (Σ b : Bool, PLift (Member D c t b)) :=
  match e : D[c]?, p with
  | some .base, .base => some ⟨_, ⟨.base e⟩⟩
  | some (.elem old r), .elem q => do
      let ⟨b,h⟩ ← verifyMember D old (project r t) q
      pure ⟨b,⟨.elem e h.down⟩⟩
  | some (.union ss), .union q =>
      match e' : selectStage t ss with
      | none => none
      | some a => do
          let ⟨b,h⟩ ← verifyMember D a.chart t q
          pure ⟨b,⟨.union e e' h.down⟩⟩
  | _, _ => none
termination_by structural p

def checkMember (D : List ChartDecl) (c : Nat) (t : NTerm) (b : Bool) (p : MemberCode) :
    Option (PLift (Member D c t b)) := do
  let ⟨a,h⟩ ← verifyMember D c t p
  if e : a = b then pure ⟨e ▸ h.down⟩ else none

structure ElemReceipt where
  old : Nat
  new : Nat
  t : NTerm
  root : NTerm
  selected : NTerm
  spare : NTerm
  oldMember : MemberCode
  oldInactive : MemberCode
  deriving DecidableEq, Repr

def ElemReceipt.ok (D : List ChartDecl) (e : ElemReceipt) : Bool :=
  decide (D[e.new]? = some (.elem e.old e.root) ∧
    e.root = .pair e.t .leaf ∧
    e.selected = sectionMap e.root e.t ∧
    e.spare = leftmost e.root e.t) &&
  (checkMember D e.old e.t true e.oldMember).isSome &&
  (checkMember D e.old e.root false e.oldInactive).isSome

/-- The finite structural equation for the reserved actor. Use the
    separate native safe-lift theorem to identify Special with full F;
    this local relation assumes neither well-foundedness nor total F. -/
inductive Special (r : NTerm) : NTerm → NTerm → Prop where
  | apply (t : NTerm) : Special r t (sectionMap r (project r t))

def checkSpecial (r t u : NTerm) : Option (PLift (Special r t u)) :=
  if h : sectionMap r (project r t) = u then
    some ⟨h ▸ Special.apply t⟩ else none

/-- Literal partial native operation, without an ambient termination axiom.
    A finite derivation computes one particular value. -/
inductive FLocal (D : List ChartDecl) (c : Nat) :
    NTerm → NTerm → NTerm → NTerm → Prop where
  | inactive {a b t} : Member D c (.pair a b) false →
      FLocal D c a b t t
  | leaf {a b} : Member D c (.pair a b) true →
      FLocal D c a b .leaf (.pair a b)
  | node {a b x y u v z} : Member D c (.pair a b) true →
      FLocal D c a b x u → FLocal D c a b y v →
      FLocal D c u v (.pair a b) z →
      FLocal D c a b (.pair x y) z

inductive FCode where
  | inactive : MemberCode → FCode
  | leaf : MemberCode → FCode
  | node : MemberCode → FCode → FCode → FCode → FCode
  deriving Repr

def verifyF (D : List ChartDecl) (c : Nat) (a b t : NTerm) (p : FCode) :
    Option {u : NTerm // FLocal D c a b t u} :=
  match p,t with
  | .inactive m,t => do
      let h ← checkMember D c (.pair a b) false m
      pure ⟨t,.inactive h.down⟩
  | .leaf m,.leaf => do
      let h ← checkMember D c (.pair a b) true m
      pure ⟨.pair a b,.leaf h.down⟩
  | .node m p q r, .pair x y => do
      let h ← checkMember D c (.pair a b) true m
      let ⟨u,hx⟩ ← verifyF D c a b x p
      let ⟨v,hy⟩ ← verifyF D c a b y q
      let ⟨z,hz⟩ ← verifyF D c u v (.pair a b) r
      pure ⟨z,.node h.down hx hy hz⟩
  | _,_ => none
termination_by structural p

end NativeLazyReceipt
