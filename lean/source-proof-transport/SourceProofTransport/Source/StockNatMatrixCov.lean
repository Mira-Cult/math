import SourceProofTransport.Source.StockIndMatrixEnvelope
import SourceProofTransport.Source.StockScopedLinkedNumber

/-! Private unrun arbitrary formula traversal for one changed original
Nat cell. Atom requests are finite literal data, prepared before solve. -/
namespace StockNatMatrixCov
open Z3Source RichGentzen RichGentzen.Signed
open StockPALeavesSymbolicThree (impF impT rightF leftT)
open StockPALeavesSymbolicSix (rightT)

structure Basis where
  value : E
  anchor : E
  fromTail : Nat
  line : Line

structure Cell where
  l : Basis
  r : Basis
  across : Line

def selfBasis (x : E) (p : Nat) : Basis := ⟨x,x,p,.refl x⟩
def selfCell (x : E) (p : Nat) : Cell := ⟨selfBasis x p,selfBasis x p,.refl x⟩

structure GuardCell where
  sort : SortTy
  index : Nat
  tag : E
  fromTail : Nat

structure Frame where
  namesL : Names
  namesR : Names
  numbers : List Cell
  guards : List GuardCell

def Frame.rev (H : Frame) : Frame :=
  ⟨H.namesR,H.namesL,H.numbers.map (fun c => ⟨c.r,c.l,.sym c.across⟩),H.guards⟩

def Frame.enter (H : Frame) (s : SortTy) (u : E) (C : Br) (gp : Nat) : Frame :=
  let tail := C.length-gp
  let guards := ⟨s,0,u,tail⟩ :: H.guards.map (fun q =>
    if q.sort = s then {q with index := q.index+1} else q)
  let nums := if s = .nat then selfCell u tail :: H.numbers else H.numbers
  ⟨StockNominalShells.push H.namesL s u,StockNominalShells.push H.namesR s u,nums,guards⟩

def atPort {α : Type} [DecidableEq α] (C : List α) (i : Nat) (a : α) : Bool :=
  decide (C[i]? = some a)

def Frame.guardAt (H : Frame) (s : SortTy) (i : Nat) (C : Br) (Q : E) : Bool :=
  H.guards.any (fun g =>
    decide (g.sort = s ∧ g.index = i ∧ g.tag = Q ∧ 0 < g.fromTail ∧ g.fromTail ≤ C.length) &&
      atPort C (C.length-g.fromTail) (pos (E.guard s Q)))

def scopedLine (H : Frame) : NumTm → Option Line
  | .var i => (H.numbers[i]?).map Cell.across
  | .zero => some (.refl .zero)
  | .succ t => (scopedLine H t).map Line.succ
  | .add a b => do
    let x ← scopedLine H a
    let y ← scopedLine H b
    return .add x y
  | .mul a b => do
    let x ← scopedLine H a
    let y ← scopedLine H b
    return .mul x y

structure NumPlan where
  term : NumTm
  values : List E
  layout : StockScopedLinkedNumber.Layout

def NumPlan.decode (p : NumPlan) : Names := fun _ i => p.values.getD i .zero
def NumPlan.value (p : NumPlan) : E := num p.decode p.term

def NumPlan.layoutAt (p : NumPlan) (extra : Nat) : StockScopedLinkedNumber.Layout :=
  p.layout.map (fun b => {b with port := extra+b.port})

def numPlan (H : Frame) (C : Br) (t : NumTm) (right : Bool) : NumPlan :=
  let B := H.numbers.map (fun p => if right then p.r else p.l)
  ⟨t,B.map Basis.value,B.map (fun v => ⟨v.anchor,C.length-v.fromTail,v.line⟩)⟩

structure NatPair where
  roof : Br
  l : NumPlan
  r : NumPlan
  line : Line

def NatPair.solve (k : Nat) (p : NatPair) : Option Tree := do
  let a := p.l.value
  let b := p.r.value
  let n := E.number a
  let m := E.number b
  let e := E.eq a b
  let C := p.roof
  if p.line.ends ≠ (a,b) then none else
  let left ← StockScopedLinkedNumber.prepareNumber k p.l.decode (p.l.layoutAt 1) p.l.term (neg n::C)
  let right ← StockScopedLinkedNumber.prepareNumber k p.r.decode (p.r.layoutAt 2) p.r.term
    (neg m::neg (.conj m e)::C)
  let t := Tree.andF n (.conj m e) left (.andF m e right (.clashE p.line))
  if t.audit k C then some t else none

structure Hole where
  path : Site
  need : NatPair

structure Plan where
  draft : Tree
  holes : List Hole

def ready (t : Tree) : Plan := ⟨t,[]⟩
def reserve (r : NatPair) : Plan := ⟨.bot,[⟨[],r⟩]⟩
def attach (seq : Site) (p : Plan) : List Hole :=
  p.holes.map (fun h => {h with path := seq ++ h.path})
def one (seq : Site) (w : Tree → Tree) (p : Plan) : Plan :=
  ⟨w p.draft,attach seq p⟩
def two (s t : Site) (w : Tree → Tree → Tree) (l r : Plan) : Plan :=
  ⟨w l.draft r.draft,attach s l ++ attach t r⟩

def notT (a : E) := one [0] (Tree.notT a)
def notF (a : E) := one [0] (Tree.notF a)
def andT (a b : E) := one [0] (Tree.andT a b)
def andF (a b : E) := two [0] [1] (Tree.andF a b)
def allT (s : Nat) (a t : E) := one [0] (Tree.allT s a t)
def fresh (s : Nat) (a : E) (n : Nat) := one [0] (Tree.fresh s a n)
def withImpF (a b : E) := one [0,0,0] (impF a b)
def withImpT (a b : E) := two [0,0] [0,1,0] (impT a b)

def natEquality (H : Frame) (a b : NumTm) (C : Br) : Option Plan := do
  let x := num H.namesL a
  let y := num H.namesL b
  let dx ← scopedLine H a
  let dy ← scopedLine H b
  let lx := E.number x
  let ly := E.number y
  let e := E.eq x y
  let D := [pos ly,pos e,pos lx,pos (.conj ly e)] ++ C
  let d := Line.trans (.sym dx) (.trans (.hyp x y) dy)
  return andT lx (.conj ly e) (andT ly e
    (reserve ⟨D,numPlan H D a true,numPlan H D b true,d⟩))

def natMember (H : Frame) (a : NumTm) (j : Nat) (C : Br) : Option Plan := do
  let R := H.namesL .real j
  if R ≠ H.namesR .real j ∨ ¬ H.guardAt .real j C R then none else
  let x := num H.namesL a
  let y := num H.namesR a
  let d ← scopedLine H a
  let z := E.equality .nat x y
  let ax := E.ap R x
  let ay := E.ap R y
  let f := E.arr ax ay
  let g := E.arr ay ax
  let pair := E.conj f g
  let B := StockEqSubstRealClass.pairBody .nat R
  let B' := E.plug x 1 B
  let D := pos (E.arr z pair) :: pos (.all 0 B') :: C
  let G := leftT z pair D
  let lower := reserve ⟨G,numPlan H G a false,numPlan H G a true,d⟩
  let up := andT f g (withImpT ax ay (ready (.clash R x)) (ready (.clash R y)))
  return allT 0 (.all 0 B) x (allT 0 B' y (withImpT z pair lower up))

def prepare (H : Frame) (phi : Fm) (C : Br) (i j : Nat) : Option Plan :=
  let A := form H.namesL phi
  let B := form H.namesR phi
  if !(atPort C i (pos A) && atPort C j (neg B)) then none else
  match phi with
  | .bot => some (ready .bot)
  | .eq .nat (.num a) (.num b) => natEquality H a b C
  | .mem .nat (.num a) (.setVar .nat r) => natMember H a r C
  | .eq _ _ _ | .mem _ _ _ =>
    if A = B then some (ready (StockCanonicalSpec.identity A C)) else none
  | .neg f => do
    let l := form H.namesL f
    let r := form H.namesR f
    let p ← prepare H.rev f (pos r::neg l::C) 0 1
    return notT l (notF r p)
  | .and f g => do
    let l := form H.namesL f
    let r := form H.namesL g
    let x := form H.namesR f
    let y := form H.namesR g
    let F := pos l::pos r::C
    let p ← prepare H f (neg x::F) 1 0
    let q ← prepare H g (neg y::F) 2 0
    return andT l r (andF x y p q)
  | .imp f g => do
    let l := form H.namesL f
    let r := form H.namesL g
    let x := form H.namesR f
    let y := form H.namesR g
    let AL := E.conj l (.neg r)
    let AR := E.conj x (.neg y)
    let F := pos x::pos (.neg y)::pos AR::neg AL::C
    let p ← prepare H.rev f (neg l::F) 1 0
    let q ← prepare H g (neg y::pos r::neg (.neg r)::F) 1 0
    return notT AL (notF AR (andT x (.neg y)
      (andF l (.neg r) p (notF r (notT y q)))))
  | .or f g => do
    let l := form H.namesL f
    let r := form H.namesL g
    let x := form H.namesR f
    let y := form H.namesR g
    let AL := E.conj (.neg l) (.neg r)
    let AR := E.conj (.neg x) (.neg y)
    let F := pos (.neg x)::pos (.neg y)::pos AR::neg AL::C
    let p ← prepare H f (neg x::pos l::neg (.neg l)::F) 1 0
    let q ← prepare H g (neg y::pos r::neg (.neg r)::F) 1 0
    return notT AL (notF AR (andT (.neg x) (.neg y)
      (andF (.neg l) (.neg r) (notF l (notT x p)) (notF r (notT y q)))))
  | .all s f => do
    let left := form (enter H.namesL s) f
    let right := form (enter H.namesR s) f
    let G0 := E.guard s (.slot 0)
    let a := bound C
    let w := E.p s.level a
    let g := E.guard s w
    let l := E.plug w 0 left
    let r := E.plug w 0 right
    let F := rightF g r (neg (E.arr g r)::C)
    let D := pos (E.arr g l)::F
    let E' := rightT g l D
    let H' := H.enter s w E' 5
    let p ← prepare H' f E' 0 4
    let gg := ready (StockCanonicalSpec.identity g (leftT g l D))
    return fresh s.level (E.arr G0 right) a
      (withImpF g r (allT s.level (E.arr G0 left) w (withImpT g l gg p)))
  | .ex s f => do
    let left := form (enter H.namesL s) f
    let right := form (enter H.namesR s) f
    let G0 := E.guard s (.slot 0)
    let aL := E.conj G0 left
    let aR := E.conj G0 right
    let uL := E.all s.level (.neg aL)
    let uR := E.all s.level (.neg aR)
    let a := bound (neg uL::C)
    let w := E.p s.level a
    let g := E.guard s w
    let l := E.plug w 0 left
    let r := E.plug w 0 right
    let F := [pos g,pos l,pos (.conj g l),neg (.neg (.conj g l)),neg uL] ++ C
    let D := [neg (.conj g r),pos (.neg (.conj g r)),pos uR] ++ F
    let E' := neg r::D
    let H' := H.enter s w E' 4
    let p ← prepare H' f E' 5 0
    let gg := ready (StockCanonicalSpec.identity g (neg g::D))
    return notT uL (fresh s.level (.neg aL) a (notF (.conj g l)
      (andT g l (notF uR (allT s.level (.neg aR) w (notT (.conj g r) (andF g r gg p)))))))
termination_by structural phi


/-- Replays precisely the path to a prepared NatPair, not membership
at some convenient equal signed formula elsewhere in the skeleton. -/
def plugAt (k : Nat) (h : Hole) (out : Tree) (C : Br) (p : Tree)
    (path : Site) : Option Tree :=
  match path,p with
  | [],.bot => if decide (C = h.need.roof) && out.audit k C then some out else none
  | 0::t,.notT a q => (plugAt k h out (neg a::C) q t).map (Tree.notT a)
  | 0::t,.notF a q => (plugAt k h out (pos a::C) q t).map (Tree.notF a)
  | 0::t,.andT a b q => (plugAt k h out (pos a::pos b::C) q t).map (Tree.andT a b)
  | 0::t,.andF a b l g => (plugAt k h out (neg a::C) l t).map (fun q => .andF a b q g)
  | 1::t,.andF a b l g => (plugAt k h out (neg b::C) g t).map (fun q => .andF a b l q)
  | 0::t,.allT s a w q =>
    (plugAt k h out (pos (E.plug w 0 a)::C) q t).map (Tree.allT s a w)
  | 0::t,.fresh s a n q =>
    (plugAt k h out (neg (E.plug (.p s n) 0 a)::C) q t).map (Tree.fresh s a n)
  | _,_ => none
termination_by structural path

def solve (k : Nat) (C : Br) (p : Plan) : Option Tree := do
  let fills ← p.holes.mapM (fun h => h.need.solve k)
  let t ← (p.holes.zip fills).foldlM
    (fun q (h,u) => plugAt k h u C q h.path) p.draft
  if t.audit k C then some t else none

def initial (r : StockIndMatrixEnvelope.Cov) : Option Frame := do
  let root := r.owner
  let ν := StockTheoryLeafEnvelope.nominal root.scope
  let k := root.context.length
  if r.body ≠ form (enter ν .nat) r.matrix ∨
      root.rule ≠ .ind r.matrix ∨ ¬ r.valid k ∨
      r.roof.drop (r.roof.length-root.target.length) ≠ root.target then none else
  let old := root.ports.filterMap (fun p =>
    match p.coordinate with
    | .guard s i => some (GuardCell.mk s i (ν s i) (root.target.length-p.index))
    | _ => none)
  let ago ← (List.range (root.context.depth .nat)).mapM (fun i => do
    let g ← old.find? (fun g => decide (g.sort = .nat ∧ g.index = i))
    return selfCell g.tag g.fromTail)
  let tail := r.roof.length-2
  let left := selfBasis r.left tail
  let other : Basis := ⟨r.point,r.left,tail,r.line⟩
  let Hn := Cell.mk left other r.line :: ago
  let raisedGuards := old.map (fun g =>
    if g.sort = SortTy.nat then {g with index := g.index+1} else g)
  return ⟨StockNominalShells.push ν .nat r.left,StockNominalShells.push ν .nat r.point,
    Hn,raisedGuards⟩

def serveCov (r : StockIndMatrixEnvelope.Cov) : Option Tree := do
  let H ← initial r
  let p ← prepare H r.matrix r.roof 3 0
  solve r.owner.context.length r.roof p

/-- True source envelope with its two actual saved directional roles. -/
def serveInd {R : StockTheoryLeafEnvelope.Root} {path : Site}
    (r : StockTheoryLeafEnvelope.Sealed R path) : Option Tree := do
  let p ← StockIndMatrixEnvelope.sealPlan r.request
  let [a,b] := p.plan.holes | none
  let f ← serveCov a.work
  let g ← serveCov b.work
  StockIndMatrixEnvelope.finish r.request p f g

namespace Smoke

def memberProof : Bool := Id.run do
  let c := StockIndMemberSymbolic.Smoke.c
  let p := StockIndMemberSymbolic.Smoke.source
  let some q := StockTheoryLeafEnvelope.seal ⟨c,p⟩ [] | return false
  return (serveInd q).isSome

def nestedPrepared : Bool := Id.run do
  let some r := StockTheoryLeafEnvelope.seal StockIndMatrixEnvelope.Smoke.nestedRoot [] | return false
  let some p := StockIndMatrixEnvelope.sealPlan r.request | return false
  let [a,b] := p.plan.holes | return false
  let some F := initial a.work | return false
  let some G := initial b.work | return false
  let some fa := prepare F a.work.matrix a.work.roof 3 0 | return false
  let some fb := prepare G b.work.matrix b.work.roof 3 0 | return false
  return fa.holes.length == 2 && fb.holes.length == 2

#guard memberProof
#guard nestedPrepared

end Smoke
end StockNatMatrixCov