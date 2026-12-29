import SourceProofTransport.Indexed.StockIndexedAndGate

/-! New proof-machine Cut/AndF canaries. A typed Cut parks its actual input
proof until the selected receiver demands the pivot. An AndF join requires
both actual ordered branch receipts, even for equal printed formulas. -/
namespace StockIndexedCutForkGate

open RichGentzen RichGentzen.Internal RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame Read ThinMap bracket)
open StockIndexedCutTree.Full (ITree)
open StockIndexedCutTree.AndGate

/-- The same focused observer on the full indexed syntax, including exact Thin maps. -/
def focusedFull {k : Nat} {C : Frame} : ITree k C → Option (Pick C)
  | @ITree.ident _ _ r _ x y h _ => some ⟨r,.ap x y,h⟩
  | .thin map t =>
    (focusedFull t).map fun q => ⟨q.role,q.atom,readParent map q.selection⟩
  | _ => none

structure CutView (k : Nat) (C : Frame) where
  formula : E
  supplierRole : Role
  pivotRole : Role
  supplier : ITree k (⟨supplierRole,neg formula⟩::C)
  receiver : Pick (⟨pivotRole,pos formula⟩::C)

def inspectCut {k C} : ITree k C → Option (CutView k C)
  | .cut a l r _ supplier receiver =>
    (focusedFull receiver).map (fun q => ⟨a,l,r,supplier,q⟩)
  | _ => none

/-- Keep the newest row fixed while reindexing a tail. -/
def underHead {C D : Frame} (a : Row) (m : Reindex C D) : Reindex (a::C) (a::D) where
  index
    | 0 => 0
    | i+1 => m.index i + 1
  hit := by
    intro i cell h
    cases i with
    | zero => exact h
    | succ i => exact m.hit i cell h

def transposeTail {C : Frame} (w : Pick C) : Option SitePick :=
  match C with
  | k::a::b::C => some ⟨k::b::a::C,w.rehost (underHead k (swapFirst a b C))⟩
  | _ => none

structure ForkView (k : Nat) (C : Frame) where
  leftFormula : E
  rightFormula : E
  leftNegative : Role
  rightNegative : Role
  leftProof : ITree k (⟨leftNegative,neg leftFormula⟩::C)
  rightProof : ITree k (⟨rightNegative,neg rightFormula⟩::C)
  leftPick : Pick (⟨leftNegative,neg leftFormula⟩::C)
  rightPick : Pick (⟨rightNegative,neg rightFormula⟩::C)

def inspectFork {k C} : ITree k C → Option (ForkView k C)
  | .andF a b l r _ p q => do
    let u ← focusedFull p
    let v ← focusedFull q
    return ⟨a,b,l,r,p,q,u,v⟩
  | _ => none

def fromLiteral (k : Nat) (C : Br) (role : Role) (claim : E) (T : CutTree) :
    Option (Producer k C) :=
  if h : neg claim ∈ C then
    if a : T.audit k C = true then some ⟨role,claim,h,T,a⟩ else none
  else none

theorem joinAudit {k : Nat} {C : Br} {a b : E} {p q : Tree}
    (w : well k C = true) (h : neg (.conj a b) ∈ C)
    (l : p.audit k (neg a::C) = true) (r : q.audit k (neg b::C) = true) :
    (Tree.andF a b p q).audit k C = true := by
  simp [Tree.audit,Tree.check,w,h,(Bool.and_eq_true_iff.mp l).2,(Bool.and_eq_true_iff.mp r).2]

namespace CutSmoke

open StockIndexedCutTree.Smoke (head atom)

def A : E := atom
def older : Role := ⟨[10],[]⟩
def pivot : Role := ⟨[11],[]⟩
def offer : Role := ⟨[12],[]⟩
def absurd : Role := ⟨[13],[]⟩
def endGoal : Role := ⟨[14],[]⟩
def ambient : Frame := [⟨older,pos A⟩,⟨absurd,pos .bot⟩,⟨endGoal,neg A⟩]
def receiver : Frame := ⟨pivot,pos A⟩::ambient

def actualCut (usePivot : Bool) : ITree 2 ambient :=
  .cut A offer pivot (by decide) (.bot (r := absurd) ⟨2,rfl⟩)
    (if usePivot then
      .ident head .zero (r := pivot) (n := endGoal) ⟨0,rfl⟩ ⟨3,rfl⟩
    else
      .ident head .zero (r := older) (n := endGoal) ⟨1,rfl⟩ ⟨3,rfl⟩)

example : (actualCut true).erase.audit 2 (bracket ambient) = true := by decide
example : (actualCut false).erase.audit 2 (bracket ambient) = true := by decide

structure Report where
  used : Role
  birth : Nat
  events : List Event
  body : Tree

def run (usePivot coherent donorOnly : Bool) : Option Report := do
  let v ← inspectCut (actualCut usePivot)
  let B := neg v.formula :: bracket ambient
  let past ← fromLiteral 2 B older A (.clash head .zero)
  let s ← tick (launch [past])
  let chosen ← if coherent then transpose v.receiver else some ⟨_,v.receiver⟩
  let s ← if chosen.2.role = v.pivotRole then do
      let born ← fromLiteral 2 B v.pivotRole v.formula v.supplier.erase
      tick {s with pending := [born]}
    else some s
  let ids := if coherent || donorOnly then [0,1] else [1,0]
  let (s,r) ← demand s chosen.2 ids
  return ⟨r.producer.source,r.birth,s.events,r.body⟩

def observed : Option Report → Option (Role × Nat × List Event) :=
  Option.map (fun x => (x.used,x.birth,x.events))

theorem demandedPivot :
    observed (run true false false) = some (pivot,1,
      [.emitted older 0,.emitted pivot 1,.selected pivot 0 1]) := by decide
theorem pivotRehost :
    observed (run true true false) = some (pivot,1,
      [.emitted older 0,.emitted pivot 1,.selected pivot 1 1]) := by decide
theorem passiveCut :
    observed (run false false false) = some (older,0,
      [.emitted older 0,.selected older 1 0]) := by decide
theorem crossedCutRefused : (run true false true).isNone = true := by decide

end CutSmoke

namespace ForkSmoke

open StockIndexedCutTree.Smoke (head atom)

def A : E := atom
def l : Role := ⟨[20],[]⟩
def r : Role := ⟨[21],[]⟩
def pair : Role := ⟨[22],[]⟩
def nl : Role := ⟨[23],[]⟩
def nr : Role := ⟨[24],[]⟩
def C : Frame := [⟨l,pos A⟩,⟨r,pos A⟩,⟨pair,neg (.conj A A)⟩]
def roof : Br := neg A :: bracket C

def source : ITree 2 C :=
  .andF A A nl nr (r := pair) ⟨2,rfl⟩
    (.ident head .zero (r := l) (n := nl) ⟨1,rfl⟩ ⟨0,rfl⟩)
    (.ident head .zero (r := r) (n := nr) ⟨2,rfl⟩ ⟨0,rfl⟩)

example : source.erase.audit 2 (bracket C) = true := by decide

structure Result where
  left : Receipt 2 roof
  right : Receipt 2 roof
  joined : Tree
  actual : joined = .andF A A left.body right.body
  events : List Event

/-- Both source branches supply actual distinct receipt births. Layout and
seats may move together; moving only the seats never makes either branch
authorized. The join waits for both authenticated deliveries. -/
def run (coherent donorOnly : Bool) : Option Result := do
  let v ← inspectFork source
  if v.leftFormula ≠ A ∨ v.rightFormula ≠ A then none else do
    let p ← fromLiteral 2 roof v.leftPick.role v.leftFormula v.leftProof.erase
    let q ← fromLiteral 2 roof v.rightPick.role v.rightFormula v.rightProof.erase
    let s ← (tick (launch [p,q])).bind tick
    let left ← if coherent then transposeTail v.leftPick else some ⟨_,v.leftPick⟩
    let right ← if coherent then transposeTail v.rightPick else some ⟨_,v.rightPick⟩
    let ids := if coherent || donorOnly then [2,1,0] else [2,0,1]
    let L ← selectReceipt s left.2 ids
    let R ← selectReceipt s right.2 ids
    if L.birth = R.birth then none else
      return ⟨L,R,.andF A A L.body R.body,rfl,s.events++
        [.selected left.2.role left.2.selection.slot L.birth,
         .selected right.2.role right.2.selection.slot R.birth]⟩

def observed (x : Option Result) : Option (Nat × Nat × List Event) :=
  x.map fun p => (p.left.birth,p.right.birth,p.events)

theorem bothBranches :
    observed (run false false) = some (0,1,
      [.emitted l 0,.emitted r 1,.selected l 1 0,.selected r 2 1]) := by decide
theorem forkRehost :
    observed (run true false) = some (0,1,
      [.emitted l 0,.emitted r 1,.selected l 2 0,.selected r 1 1]) := by decide
theorem crossedForkRefused : (run false true).isNone = true := by decide

theorem pairClosed (p : Result) : p.joined.audit 2 (bracket C) = true := by
  rw [p.actual]
  exact joinAudit (by decide) (by decide) p.left.audited p.right.audited

end ForkSmoke

#eval (show IO Unit from do
  let some u := CutSmoke.run true false false | throw <| IO.userError "cut failed"
  let some v := CutSmoke.run false false false | throw <| IO.userError "passive cut failed"
  let some p := ForkSmoke.run false false | throw <| IO.userError "fork failed"
  let some q := ForkSmoke.run true false | throw <| IO.userError "coherent fork failed"
  let (.bot,.clash _ _) := (u.body,v.body) | throw <| IO.userError "wrong cut producer"
  unless p.joined.audit 2 (bracket ForkSmoke.C) && q.joined.audit 2 (bracket ForkSmoke.C) do
    throw <| IO.userError "unverified actual AndF join"
  IO.println s!"demanded cut: {u.events.length} events; passive cut: {v.events.length} events (each includes selection)"
  IO.println s!"AndF authentic receipt pair {p.left.birth}/{p.right.birth}; coherent pair {q.left.birth}/{q.right.birth}; both audited")

#print axioms joinAudit
#print axioms CutSmoke.demandedPivot
#print axioms CutSmoke.pivotRehost
#print axioms CutSmoke.passiveCut
#print axioms CutSmoke.crossedCutRefused
#print axioms ForkSmoke.pairClosed
#print axioms ForkSmoke.bothBranches
#print axioms ForkSmoke.forkRehost
#print axioms ForkSmoke.crossedForkRefused
end StockIndexedCutForkGate

