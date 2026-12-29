import SourceProofTransport.Source.StockSealedRelationTermSelf
import GuardedSequentEditor.Occurrence.Envelope

/-! Private unrun source formula recursion for an arbitrary changed set
sort. Distinct source guard roles persist through modal/fresh scopes. -/
namespace StockSetMatrixCov
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf
open StockPALeavesSymbolicThree (rightF leftT)
open StockPALeavesSymbolicSix (rightT)

structure SetView where
  sort : SortTy
  index : Nat
  left : E
  right : E
  baseWidth : Nat
  d : Desc

structure NatPort where
  tag : E
  tailDistance : Nat

structure Frame where
  namesL : Names
  namesR : Names
  views : List SetView
  numbers : List NatPort

def Frame.rev (H : Frame) : Frame :=
  ⟨H.namesR,H.namesL,H.views.map (fun v => {v with left := v.right,right := v.left,d := .sym v.d}),
    H.numbers⟩

def Frame.enter (H : Frame) (s : SortTy) (u : E) (C : Br) (gp : Nat) : Frame :=
  let V := H.views.map (fun v => if v.sort = s then {v with index := v.index+1} else v)
  let (V',N) := match s with
    | .nat => (V,NatPort.mk u (C.length-gp)::H.numbers)
    | .set _ => (⟨s,0,u,u,C.length,.read u u gp⟩::V,H.numbers)
  ⟨StockNominalShells.push H.namesL s u,StockNominalShells.push H.namesR s u,V',N⟩

/-- Original lower premise arrives from the actual scoped Cov/Comp
branch. An arbitrary free name or stale proof tree does not supply it. -/
def start (owner : StockTheoryLeafEnvelope.Request) (changed : SortTy)
    (a b : E) (C : Br) (relationPort : Nat) : Option Frame := do
  let .set _ := changed | none
  let ν := StockTheoryLeafEnvelope.nominal owner.scope
  let d := C.length-owner.target.length
  if C.drop d ≠ owner.target ∨ ¬ atPort C relationPort (pos (E.equality changed a b)) then none else
  let old := owner.ports.filterMap (fun p =>
    match p.coordinate with
    | .guard s i => some (s,i,p.index)
    | _ => none)
  let views : List SetView := old.filterMap (fun (s,i,p) =>
    match s with
    | .nat => none
    | .set _ =>
      let x := ν s i
      some ⟨s,(if s = changed then i+1 else i),x,x,C.length,.read x x (d+p)⟩)
  let nums ← (List.range (owner.context.depth .nat)).mapM (fun i => do
    let (_,_,p) ← old.find? (fun (s,j,_) => decide (s = .nat ∧ i = j))
    return NatPort.mk (ν .nat i) (owner.target.length-p))
  return ⟨StockNominalShells.push ν changed a,StockNominalShells.push ν changed b,
    ⟨changed,0,a,b,C.length,.read a b relationPort⟩::views,nums⟩

def Frame.term (H : Frame) (s : SortTy) (w : Tm) (C : Br) : Option (E × E × Desc) :=
  match s,w with
  | .nat,.num t => do
    let values := H.numbers.map NatPort.tag
    let layout := H.numbers.map (fun p =>
      StockScopedLinkedNumber.Basis.mk p.tag (C.length-p.tailDistance) (.refl p.tag))
    let recp : NatTerm := ⟨t,values,layout⟩
    let x := recp.value
    if x = num H.namesL t ∧ x = num H.namesR t then some (x,x,.natTermSelf recp) else none
  | .set s',.setVar t i => do
    if s' ≠ t then none else
    let v ← H.views.find? (fun v => decide (v.sort = s ∧ v.index = i))
    if v.left ≠ H.namesL s i ∨ v.right ≠ H.namesR s i ∨ C.length < v.baseWidth then none else
    return (v.left,v.right,v.d.raise (C.length-v.baseWidth))
  | _,_ => none

abbrev Plan := Sketch

def ready := Sketch.ready
def notT := Sketch.notT
def notF := Sketch.notF
def andT := Sketch.andT
def andF := Sketch.andF
def allT := Sketch.allT
def fresh := Sketch.fresh
def withImpT := impT'
def withImpF := impF'

def setEquality (H : Frame) (s : SortTy) (a b : Tm) (C : Br)
    (i j : Nat) : Option Plan := do
  let (x,u,d) ← H.term s a C
  let (y,v,e) ← H.term s b C
  if !(atPort C i (pos (E.equality s x y)) &&
      atPort C j (neg (E.equality s u v))) then none else
  let q := Desc.trans (.sym d) (.trans (.read x y i) e)
  return .hole ⟨s,.relation,q,C,j⟩

def setMember (H : Frame) (elem : SortTy) (a q : Tm) (C : Br) : Option Plan := do
  let (x,y,d) ← H.term elem a C
  let (_,Y,e) ← H.term (.set elem) q C
  move elem e 0 x y d false C (fun _ => some (ready (.clash Y y)))

def prepare (H : Frame) (phi : Fm) (C : Br) (i j : Nat) : Option Plan :=
  let A := form H.namesL phi
  let B := form H.namesR phi
  if !(atPort C i (pos A) && atPort C j (neg B)) then none else
  match phi with
  | .bot => some (ready .bot)
  | .eq s x y =>
    if A = B then some (ready (StockCanonicalSpec.identity A C))
    else match s with
      | .nat => none
      | .set _ => setEquality H s x y C i j
  | .mem elem a q =>
    if A = B then some (ready (StockCanonicalSpec.identity A C))
    else setMember H elem a q C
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


/-- Plan contains no callback owned by an input. Its only proof subrequests
are closed sealed descriptors at exact typed roots. -/
def solve (k : Nat) (C : Br) (p : Plan) : Option Tree := do
  let t ← StockSealedRelationTermSelf.fill
    (fun r => if r.sort.level < k then StockSealedRelationTermSelf.solve k r else none) C p
  if t.audit k C then some t else none

/-- Optional exact EqSubst entry for an original guarded set equation.
No new equation is extracted from a runtime/member result. -/
def eqSubst {root : StockTheoryLeafEnvelope.Root} {path : Site}
    (r : StockTheoryLeafEnvelope.Sealed root path) : Option Tree := do
  let req := r.request
  let .eqSubst s a b phi := req.rule | none
  let n := req.ports.length-3
  let ν := StockTheoryLeafEnvelope.nominal req.scope
  let C := req.target
  let H ← start req s (obj ν a) (obj ν b) C n
  let p ← prepare H phi C (n+1) (n+2)
  solve req.context.length C p

namespace Smoke

def original : StockTheoryLeafEnvelope.Root :=
  ⟨[0,2,1],.eqSubst .real (.setVar .nat 0) (.setVar .nat 1) (.memR 0 0)⟩

/-- Real head changes, Nat argument is Sx. The inherited +N(x) is
the only Number sign; lower self Rel(Sx,Sx) is computed, not assumed. -/
def compound : StockTheoryLeafEnvelope.Root :=
  ⟨[1,2],.eqSubst .real (.setVar .nat 0) (.setVar .nat 1) (.memN (.succ (.var 0)) 0)⟩

def accepts (r : StockTheoryLeafEnvelope.Root) : Bool :=
  match StockTheoryLeafEnvelope.seal r [] with
  | none => false
  | some q => (eqSubst q).isSome

#guard accepts original
#guard accepts compound

end Smoke
end StockSetMatrixCov
