import GuardedSequent.CutProof.InternalCheck

/-! Unrun independent common syntax/position vocabulary. No compiler,
normalizer, Stock identity kit, or test module is needed to import it. -/
namespace StockLogicalBase
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal

def embed : Tree → CutTree
  | .bot => .bot
  | .clash x y => .clash x y
  | .clashE d => .clashE d
  | .impossible x d => .impossible x d
  | .notT a p => .notT a (embed p)
  | .notF a p => .notF a (embed p)
  | .andT a b p => .andT a b (embed p)
  | .andF a b p q => .andF a b (embed p) (embed q)
  | .allT s a t p => .allT s a t (embed p)
  | .fresh s a n p => .fresh s a n (embed p)
  | .betaT s a t p => .betaT s a t (embed p)
  | .betaF s a t p => .betaF s a t (embed p)

theorem embed_check (p : Tree) (k : Nat) (C : Br) :
    (embed p).check k C = p.check k C := by
  induction p generalizing C <;> simp [embed,CutTree.check,Tree.check] <;> simp only [*]

/-- Executable source height for recursive auditing; both premises reuse the
same remaining depth, whereas the threaded tape still tracks all nodes. -/
def sourceHeight : Pf → Nat
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p
  | .unfocusR _ p | .negL p | .negR p | .impR p | .andL1 _ p
  | .andL2 _ p | .orR1 _ p | .orR2 _ p | .allL _ _ _ p
  | .allR _ _ _ p | .exR _ _ _ p | .exL _ _ _ p => sourceHeight p + 1
  | .cut _ p q | .impL p q | .andR p q | .orL p q =>
      max (sourceHeight p) (sourceHeight q) + 1
  | .id _ | .botL | .comp _ _ | .ext _ | .ind _ | .eqRefl _ _
  | .eqSubst _ _ _ _ | .pa _ => 1

inductive Side where
  | left | right
  deriving DecidableEq, Repr

inductive Origin where
  | old (side : Side) (slot : Nat)
  | introduced (slot : Nat)
  deriving DecidableEq, Repr

inductive Head where
  | ident | bot | weakenL | weakenR | contractL | contractR | unfocusL | unfocusR
  | cut | negL | negR | andL1 | andL2 | andR | impL | impR | orL | orR1 | orR2
  deriving DecidableEq, Repr

/-- Maps logical child sides to exact parent roles or newly prepended
positions. The guard block is unchanged on this fragment. The indices
of introduced rows are local at this child thin's enclosing bracket. -/
structure Arc where
  arm : Nat
  thinPath : List Nat
  added : Br
  lhs : List Origin
  rhs : List Origin
  deriving DecidableEq, Repr

def older (side : Side) (start count : Nat) : List Origin :=
  (List.range count).map fun i => .old side (start+i)

def keepL (q : Seq) := older .left 0 q.ant.length
def keepR (q : Seq) := older .right 0 q.suc.length

/-- Two different indexed child positions, neither of them a new parent role. -/
def contracted (side : Side) (count : Nat) : List Origin :=
  (List.range count).map fun i => .old side (i - 1)

/-- Inverse occurrence map for inserting the first child formula at k. -/
def unfocused (side : Side) (k count : Nat) : List Origin :=
  (List.range count).map fun i =>
    .old side (if i = 0 then k else if i ≤ k then i-1 else i)

/-- When both formulas print alike, the authored choice still determines
which output of the preceding andT is selected by the next notT. -/
def orInjection : Head → Option Nat
  | .orR1 => some 0
  | .orR2 => some 1
  | _ => none

/-- Resolve inherited roles by canonical guards, then left, then right
blocks. The occurrence coordinate survives even when the entry compares
equal to another signed formula. No membership search is used here. -/
def physical (c : Ctx) (q : Seq) (added : Nat) : Origin → Nat
  | .introduced i => i
  | .old .left i => added + (freeGuards c).length + i
  | .old .right i => added + (freeGuards c).length + q.ant.length + i

/-- Validate strict positional readback at a child's thin aperture.
The expected origin choices still come from build, not this formula test. -/
def arcOK (c : Ctx) (parent child : Seq) (a : Arc) : Bool :=
  let C := a.added ++ translate c parent
  let valid := fun o : Origin =>
    match o with
    | .introduced i => decide (i < a.added.length)
    | .old .left i => decide (i < parent.ant.length)
    | .old .right i => decide (i < parent.suc.length)
  let test := fun (f : E → Signed) (o : Origin × Fm) =>
    valid o.1 && decide (C[physical c parent a.added.length o.1]? = some (f (form names o.2)))
  decide (a.lhs.length = child.ant.length) &&
    decide (a.rhs.length = child.suc.length) &&
    (a.lhs.zip child.ant).all (test pos) &&
    (a.rhs.zip child.suc).all (test neg)


/-- Pure source fixtures, not a second compiler or reifier. -/
def regression (a : Fm) : Pf := .cut a (.wkR a (.id a)) (.wkL a (.id a))
def badRhs (a : Fm) : Pf := .cut a (.id a) (.wkL a (.id a))
def atom : Fm := .memN .zero 0
def atomCtx : Ctx := [0,1]

end StockLogicalBase
#print axioms StockLogicalBase.embed_check
