import SourceProofTransport.Source.StockScopedLinkedNumber

/-! Private unrun finite syntax for prepared higher relation requests.
Preparation never takes a solved lower tree as input. -/
namespace StockSealedRelationTermSelf
open Z3Source RichGentzen RichGentzen.Signed
open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)

structure NatTerm where
  authored : NumTm
  values : List E
  basis : StockScopedLinkedNumber.Layout

def NatTerm.decode (p : NatTerm) : Names := fun _ i => p.values.getD i .zero
def NatTerm.value (p : NatTerm) : E := num p.decode p.authored
def NatTerm.raise (p : NatTerm) (j : Nat) : NatTerm :=
  {p with basis := p.basis.map (fun b => {b with port := j+b.port})}

inductive Desc where
  | read (x y : E) (port : Nat)
  | natSelf (x : E) (numPort : Nat)
  | natTermSelf (body : NatTerm)
  | natLink (x y : E) (eqPort numPort : Nat) (fromRight : Bool)
  | diagonal (x y : E) (goodPort pointPort : Nat)
  | sym (d : Desc)
  | trans (d e : Desc)

def Desc.ends : Desc → Option (E × E)
  | .read x y _ | .natLink x y _ _ _ | .diagonal x y _ _ => some (x,y)
  | .natSelf x _ => some (x,x)
  | .natTermSelf t => some (t.value,t.value)
  | .sym d => (d.ends).map fun p => (p.2,p.1)
  | .trans d e => do
      let (x,y) ← d.ends
      let (y',z) ← e.ends
      if y = y' then some (x,z) else none

def Desc.raise (n : Nat) : Desc → Desc
  | .read x y p => .read x y (n+p)
  | .natSelf x p => .natSelf x (n+p)
  | .natTermSelf t => .natTermSelf (t.raise n)
  | .natLink x y p q r => .natLink x y (n+p) (n+q) r
  | .diagonal x y p q => .diagonal x y (n+p) (n+q)
  | .sym d => .sym (d.raise n)
  | .trans d e => .trans (d.raise n) (e.raise n)

inductive Mode where
  | relation | good
  deriving DecidableEq, Repr

structure Request where
  sort : SortTy
  mode : Mode
  d : Desc
  roof : Br
  negativePort : Nat

def goal (s : SortTy) (m : Mode) (x y : E) : Option E :=
  match m with
  | .relation => some (E.equality s x y)
  | .good => match s with
    | .nat => some (E.number y)
    | .set _ => if x = y then some (E.guard s y) else none

def atPort {α : Type} [DecidableEq α] (C : List α) (i : Nat) (v : α) : Bool :=
  decide (C[i]? = some v)

inductive Sketch where
  | ready (p : Tree)
  | hole (r : Request)
  | notT (a : E) (p : Sketch)
  | notF (a : E) (p : Sketch)
  | andT (a b : E) (p : Sketch)
  | andF (a b : E) (p q : Sketch)
  | allT (s : Nat) (a t : E) (p : Sketch)
  | fresh (s : Nat) (a : E) (n : Nat) (p : Sketch)

def impT' (a b : E) (p q : Sketch) : Sketch :=
  .notT (.conj a (.neg b)) (.andF a (.neg b) p (.notF b q))

def impF' (a b : E) (p : Sketch) : Sketch :=
  .notF (.conj a (.neg b)) (.andT a (.neg b) (.notT b p))

def diagonal (s : SortTy) (x y : E) : E :=
  .all s.level (E.arr (E.guard s (.slot 0))
    (E.iff (.ap (x.up 0) (.slot 0)) (.ap (y.up 0) (.slot 0))))

def relBody (t : SortTy) (x y : E) : E :=
  E.arr (.equality t (.slot 1) (.slot 0))
    (E.iff (.ap x.up2 (.slot 1)) (.ap y.up2 (.slot 0)))

abbrev Continue := Br → Option Sketch

def useMethod (X a Y b : E) (C : Br) (k : Continue) : Option Sketch := do
  let l := E.ap X a
  let r := E.ap Y b
  let p ← k (rightT l r C)
  return impT' l r (.ready (.clash X a)) p

def openIff (z : E) (t : SortTy) (x a y b : E)
    (q : Desc) (m : Mode) (rev : Bool) (C : Br) (k : Continue) : Option Sketch := do
  let f := E.arr (.ap x a) (.ap y b)
  let g := E.arr (.ap y b) (.ap x a)
  let I := E.conj f g
  let L := leftT z I C
  let R := pos f :: pos g :: rightT z I C
  let yes ← if rev then useMethod y b x a R k else useMethod x a y b R k
  -- q is relative to C. The left implication branch adds two rows.
  return impT' z I (.hole ⟨t,m,q.raise 2,L,0⟩) (.andT f g yes)

def opening (t : SortTy) (x y a b : E) (q : Desc)
    (rev : Bool) (C : Br) (k : Continue) : Option Sketch := do
  let m := relBody t x y
  let m' := E.plug a 1 m
  let z := E.equality t a b
  let I := E.iff (.ap x a) (.ap y b)
  let D := pos (E.arr z I) :: pos (.all t.level m') :: C
  let p ← openIff z t x a y b (q.raise 2) .relation rev D k
  return .allT t.level (.all t.level m) a (.allT t.level m' b p)

def point (t : SortTy) (x y b : E) (q : Desc)
    (rev : Bool) (C : Br) (k : Continue) : Option Sketch := do
  let m := E.arr (E.guard t (.slot 0))
    (E.iff (.ap (x.up 0) (.slot 0)) (.ap (y.up 0) (.slot 0)))
  let z := E.guard t b
  let I := E.iff (.ap x b) (.ap y b)
  let p ← openIff z t x b y b (q.raise 1) .good rev (pos (E.arr z I) :: C) k
  return .allT t.level m b p

/-- Same-rank recursion on the original descriptor only. Lower requests
are syntax holes. Later method entries see a prepared signed roof, never
the result of a lower Fill. The argument-pair descriptor is relative to C. -/
def move (t : SortTy) (d : Desc) (offset : Nat) (a b : E) (q : Desc)
    (rev : Bool) (C : Br) (k : Continue) : Option Sketch :=
  match d with
  | .read x y i =>
    if atPort C (offset+i) (pos (E.equality (.set t) x y)) then opening t x y a b q rev C k
    else none
  | .diagonal x y ig ip =>
    if atPort C (offset+ig) (pos (E.guard (.set t) x)) &&
        atPort C (offset+ip) (pos (diagonal t x y)) then
      let there := Desc.trans (.sym q) q
      if rev then point t x y b there true C (fun D =>
        opening t x x a b (q.raise (D.length-C.length)) true D k)
      else opening t x x a b q false C (fun D =>
        point t x y b (there.raise (D.length-C.length)) false D k)
    else none
  | .sym h => move t h offset b a (.sym q) (!rev) C k
  | .trans h j =>
    let there := Desc.trans (.sym q) q
    if rev then move t j offset b b there true C (fun D =>
      move t h (offset+(D.length-C.length)) a b
        (q.raise (D.length-C.length)) true D k)
    else move t h offset a b q false C (fun D =>
      move t j (offset+(D.length-C.length)) b b
        (there.raise (D.length-C.length)) false D k)
  | _ => none
termination_by structural d

/-- A typed lower Number recipe may be authored syntax and need not
already occur as a positive Number formula in the surrounding proof. -/
inductive NumSupport where
  | old (source : E) (port : Nat) (line : Line)
  | term (recipe : NatTerm)

def NumSupport.raise (q : NumSupport) (e : Nat) : NumSupport :=
  match q with
  | .old x p l => .old x (e+p) l
  | .term t => .term (t.raise e)

def NumSupport.solve (k : Nat) (p : NumSupport) (dest : E) (C : Br) : Option Tree :=
  match p with
  | .old src i d => do
    if !(atPort C i (pos (.number src))) then none else
    if d.ends ≠ (src,dest) ∨ ¬ d.check k C then none else
    if src = dest then some (StockCanonicalSpec.identity (E.number dest) C)
    else some (numberFrom C src dest d)
  | .term t =>
    if t.value = dest then StockScopedLinkedNumber.prepareNumber k t.decode t.basis t.authored C
    else none

structure NatView where
  left : NumSupport
  right : NumSupport
  across : Line

abbrev FinishNat := Br → NatView → Option Tree

def expose (d : Desc) (offset : Nat) (C : Br) (f : FinishNat) : Option Tree :=
  match d with
  | .read x y i =>
    let nx := E.number x
    let ny := E.number y
    let e := E.eq x y
    if atPort C (offset+i) (pos (E.equality .nat x y)) then do
      let D := [pos ny,pos e,pos nx,pos (.conj ny e)] ++ C
      let p ← f D ⟨.old x 2 (.refl x),.old y 0 (.refl y),.hyp x y⟩
      return .andT nx (.conj ny e) (.andT ny e p)
    else none
  | .natSelf x i =>
    if atPort C (offset+i) (pos (.number x)) then
      let n := NumSupport.old x (offset+i) (.refl x)
      f C ⟨n,n,.refl x⟩
    else none
  | .natTermSelf t =>
    let n := NumSupport.term (t.raise offset)
    f C ⟨n,n,.refl t.value⟩
  | .natLink x y ie inum rev =>
    let n := if rev then y else x
    let e := Line.hyp x y
    let j := offset+inum
    if atPort C (offset+ie) (pos (.eq x y)) && atPort C j (pos (.number n)) then
      if rev then f C ⟨.old y j (.sym e),.old y j (.refl y),e⟩
      else f C ⟨.old x j (.refl x),.old x j e,e⟩
    else none
  | .sym h => expose h offset C (fun D v => f D ⟨v.right,v.left,.sym v.across⟩)
  | .trans h j =>
    expose h offset C (fun D v => expose j (offset+(D.length-C.length)) D
      (fun F w => f F ⟨v.left.raise (F.length-D.length),w.right,.trans v.across w.across⟩))
  | .diagonal _ _ _ _ => none
termination_by structural d

def natRefute (k : Nat) (r : Request) (x y : E) : Option Tree :=
  expose r.d 0 r.roof (fun C v => do
    if v.across.ends ≠ (x,y) ∨ ¬ v.across.check k C then none else
    match r.mode with
    | .good => v.right.solve k y C
    | .relation =>
      let nx := E.number x
      let ny := E.number y
      let e := E.eq x y
      let p ← (v.left.raise 1).solve k x (neg nx::C)
      let q ← (v.right.raise 2).solve k y (neg ny::neg (.conj ny e)::C)
      return .andF nx (.conj ny e) p (.andF ny e q (.clashE v.across)))

def setRefute (t : SortTy) (r : Request) (x y : E) : Option Sketch := do
  let C := r.roof
  let m := relBody t x y
  let j := t.level
  let n := bound C
  let a := E.p j n
  let m' := E.plug a 1 m
  let D := neg (.all j m') :: C
  let n' := bound D
  let b := E.p j n'
  let xa := E.ap x a
  let yb := E.ap y b
  let z := E.equality t a b
  let f := E.arr xa yb
  let g := E.arr yb xa
  let I := E.conj f g
  let F := rightF z I (neg (E.arr z I) :: D)
  let L := rightF xa yb (neg f :: F)
  let R := rightF yb xa (neg g :: F)
  let q := Desc.read a b 6
  let p ← move t r.d (L.length-C.length) a b q false L (fun _ => some (.ready (.clash y b)))
  let q' ← move t r.d (R.length-C.length) a b q true R (fun _ => some (.ready (.clash x a)))
  return .fresh j (.all j m) n (.fresh j m' n'
    (impF' z I (.andF f g (impF' xa yb p) (impF' yb xa q'))))

def prepare (k : Nat) (r : Request) : Option Sketch := do
  let (x,y) ← r.d.ends
  let wanted ← goal r.sort r.mode x y
  if !(atPort r.roof r.negativePort (neg wanted)) then none else
  match r.sort with
  | .nat => (natRefute k r x y).map Sketch.ready
  | .set t => setRefute t r x y

/-- Replay the logical path and compare the entire signed roof of a hole,
before delegating to a certified separate lower-rank solve. -/
def fill (sub : Request → Option Tree) (C : Br) : Sketch → Option Tree
  | .ready p => some p
  | .hole r => if C = r.roof then sub r else none
  | .notT a p => (fill sub (neg a :: C) p).map (Tree.notT a)
  | .notF a p => (fill sub (pos a :: C) p).map (Tree.notF a)
  | .andT a b p => (fill sub (pos a :: pos b :: C) p).map (Tree.andT a b)
  | .andF a b p q => do
    let l ← fill sub (neg a :: C) p
    let r ← fill sub (neg b :: C) q
    return .andF a b l r
  | .allT s a t p => (fill sub (pos (E.plug t 0 a) :: C) p).map (Tree.allT s a t)
  | .fresh s a n p => (fill sub (neg (E.plug (.p s n) 0 a) :: C) p).map (Tree.fresh s a n)

def solveFuel (k fuel : Nat) (r : Request) : Option Tree :=
  match fuel with
  | 0 => none
  | n+1 => do
    let s ← prepare k r
    let p ← fill (fun q => if q.sort.level < r.sort.level then solveFuel k n q else none) r.roof s
    if p.audit k r.roof then some p else none
termination_by structural fuel

def solve (k : Nat) (r : Request) : Option Tree :=
  solveFuel k (r.sort.level+1) r

namespace Smoke

def x : E := .p 0 10
def body : NatTerm := ⟨.succ (.var 0),[x],[⟨x,1,.refl x⟩]⟩
def C : Br := [neg (.equality .nat (.succ x) (.succ x)),pos (.number x)]
def q : Request := ⟨.nat,.relation,.natTermSelf body,C,0⟩

#guard (solve 2 q).isSome
#guard !(solve 2 {q with d := .natSelf (.succ x) 1}).isSome

end Smoke
end StockSealedRelationTermSelf
