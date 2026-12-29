import SourceProofTransport.Source.StockCanonicalArc

/-! Unrun whole-source ordered audit. Build is never called by this module.
A witness sibling is projected from the actual target and checked there;
if a literal kit is nominated, its literal tree must be the one installed. -/
namespace StockCanonicalArcAll
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockLogicalInput23 StockCanonicalArc
open StockLogicalBase (Arc older keepL keepR physical embed)
open StockNominalShells (bracket G B allBody exBody)

/- Only this optional checking module needs exact equality on literal
payloads. Equality includes arithmetic Lines, not just printer strings. -/
deriving instance DecidableEq for Line
deriving instance DecidableEq for CutTree

def canonical (F : Frame) (a : Fm) : E := form F.names a

def logical (F : Frame) (c : Ctx) (src dst : Site) (p : Pf) (arm : Nat) :
    Option Wanted := do
  let q ← infer c p
  let l0 := physical c q 0 (.old .left 0)
  let r0 := physical c q 0 (.old .right 0)
  match p,arm with
  | .negL d,0 =>
    let r ← infer c d
    let main ← q.ant.head?
    let .neg a := main | none
    let A := canonical F a
    let e : Arc :=
      ⟨0,[0],[neg A],older .left 1 r.ant.length,.introduced 0 :: older .right 0 r.suc.tail.length⟩
    return wantPlain F c src dst q r d .negL e [⟨.notT A,some l0⟩]
  | .negR d,0 =>
    let r ← infer c d
    let main ← q.suc.head?
    let .neg a := main | none
    let A := canonical F a
    let e : Arc :=
      ⟨0,[0],[pos A],.introduced 0 :: older .left 0 r.ant.tail.length,older .right 1 r.suc.length⟩
    return wantPlain F c src dst q r d .negR e [⟨.notF A,some r0⟩]
  | .andL1 _ d,0 =>
    let r ← infer c d
    let main ← q.ant.head?
    let .and a b := main | none
    let A := canonical F a
    let B := canonical F b
    let e : Arc := ⟨0,[0],[pos A,pos B],.introduced 0 :: older .left 1 r.ant.tail.length,keepR r⟩
    return wantPlain F c src dst q r d .andL1 e [⟨.andT A B,some l0⟩]
  | .andL2 _ d,0 =>
    let r ← infer c d
    let main ← q.ant.head?
    let .and a b := main | none
    let A := canonical F a
    let B := canonical F b
    let e : Arc := ⟨0,[0],[pos A,pos B],.introduced 1 :: older .left 1 r.ant.tail.length,keepR r⟩
    return wantPlain F c src dst q r d .andL2 e [⟨.andT A B,some l0⟩]
  | .andR lp rp,i =>
    let (d,one) ← (match i with | 0 => some (lp,true) | 1 => some (rp,false) | _ => none)
    let r ← infer c d
    let main ← q.suc.head?
    let .and a b := main | none
    let A := canonical F a
    let B := canonical F b
    let focus := if one then A else B
    let op := if one then Op.andF1 A B else Op.andF2 A B
    let e : Arc := ⟨i,[i],[neg focus],keepL r,.introduced 0 :: older .right 1 r.suc.tail.length⟩
    return wantPlain F c src dst q r d .andR e [⟨op,some r0⟩]
  | .impL lp rp,i =>
    let main ← q.ant.head?
    let .imp a b := main | none
    let A := canonical F a
    let B := canonical F b
    let K := E.conj A (.neg B)
    match i with
    | 0 =>
      let r ← infer c lp
      let e : Arc := ⟨0,[0,0],[neg A,neg K],older .left 1 r.ant.length,
        .introduced 0 :: older .right 0 r.suc.tail.length⟩
      return wantPlain F c src dst q r lp .impL e [⟨.notT K,some l0⟩,⟨.andF1 A (.neg B),some 0⟩]
    | 1 =>
      let r ← infer c rp
      let e : Arc := ⟨1,[0,1,0],[pos B,neg (.neg B),neg K],
        .introduced 0 :: older .left 1 r.ant.tail.length,keepR r⟩
      return wantPlain F c src dst q r rp .impL e
        [⟨.notT K,some l0⟩,⟨.andF2 A (.neg B),some 0⟩,⟨.notF B,some 0⟩]
    | _ => none
  | .impR d,0 =>
    let r ← infer c d
    let main ← q.suc.head?
    let .imp a b := main | none
    let A := canonical F a
    let B := canonical F b
    let K := E.conj A (.neg B)
    let e : Arc := ⟨0,[0,0,0],[neg B,pos A,pos (.neg B),pos K],
      .introduced 1 :: older .left 0 r.ant.tail.length,.introduced 0 :: older .right 1 r.suc.tail.length⟩
    return wantPlain F c src dst q r d .impR e
      [⟨.notF K,some r0⟩,⟨.andT A (.neg B),some 0⟩,⟨.notT B,some 1⟩]
  | .orL lp rp,i =>
    let (d,one) ← (match i with | 0 => some (lp,true) | 1 => some (rp,false) | _ => none)
    let r ← infer c d
    let main ← q.ant.head?
    let .or a b := main | none
    let A := canonical F a
    let B := canonical F b
    let K := E.conj (.neg A) (.neg B)
    let focus := if one then A else B
    let op := if one then Op.andF1 (.neg A) (.neg B) else Op.andF2 (.neg A) (.neg B)
    let e : Arc := ⟨i,[0,i,0],[pos focus,neg (.neg focus),neg K],
      .introduced 0 :: older .left 1 r.ant.tail.length,keepR r⟩
    return wantPlain F c src dst q r d .orL e
      [⟨.notT K,some l0⟩,⟨op,some 0⟩,⟨.notF focus,some 0⟩]
  | _,_ => none

structure WitnessWanted where
  body : Wanted
  guardQuery : GuardRequest

/-- AllL/ExR recipes are determined by the original source's actual
witness and accepted infer; no kit or proof emitter is asked here. -/
def specializes (F : Frame) (c : Ctx) (src dst : Site) (p : Pf) :
    Option WitnessWanted := do
  let q ← infer c p
  let C := bracket F.names c q
  match p with
  | .allL s a w d =>
    let r ← infer c d
    let h := form (RichGentzen.enter F.names s) a
    let t := obj F.names w
    let g := G s t
    let b := B h t
    let k := E.conj g (.neg b)
    let e : Arc := ⟨0,[0,0,1,0],[pos b,neg (.neg b),neg k,pos (.neg k)],
      .introduced 0 :: older .left 1 r.ant.tail.length,keepR r⟩
    let pos0 := physical c q 0 (.old .left 0)
    let ops := [⟨.allT s.level (allBody s h) t,some pos0⟩,⟨.notT k,some 0⟩,
      ⟨.andF2 g (.neg b),some 0⟩,⟨.notF b,some 0⟩]
    let W : Wanted := ⟨src,dst,.allL,F,F,c,c,q,r,d,⟨e,oldGuards c,F.scope⟩,ops⟩
    let R : GuardRequest :=
      ⟨.allL,src,F.scope,c,s,a,w,t,[0,0,0],neg g :: neg k :: pos (.neg k) :: C,g,3⟩
    return ⟨W,R⟩
  | .exR s a w d =>
    let r ← infer c d
    let h := form (RichGentzen.enter F.names s) a
    let t := obj F.names w
    let U := E.all s.level (.neg (exBody s h))
    let g := G s t
    let b := B h t
    let j := E.conj g b
    let e : Arc := ⟨0,[0,0,0,1],[neg b,neg j,pos (.neg j),pos U],
      keepL r,.introduced 0 :: older .right 1 r.suc.tail.length⟩
    let neg0 := physical c q 0 (.old .right 0)
    let ops := [⟨.notF U,some neg0⟩,⟨.allT s.level (.neg (exBody s h)) t,some 0⟩,
      ⟨.notT j,some 0⟩,⟨.andF2 g b,some 0⟩]
    let W : Wanted := ⟨src,dst,.exR,F,F,c,c,q,r,d,⟨e,oldGuards c,F.scope⟩,ops⟩
    let R : GuardRequest := ⟨.exR,src,F.scope,c,s,a,w,t,[0,0,0,0],
      neg g :: neg j :: pos (.neg j) :: pos U :: C,g,4⟩
    return ⟨W,R⟩
  | _ => none

/-- This is the actual left branch of the actual AndF in the shell. It may
have any admitted internal proof shape, not necessarily a Thin. -/
def actualGuard (C : Br) (mode : WitnessRule) (tree : CutTree) : Option (Br × CutTree) :=
  match mode,tree with
  | .allL,.allT _ a w (.notT k (.andF g _ left _)) =>
    some (neg g :: neg k :: pos (E.plug w 0 a) :: C,left)
  | .exR,.notF U (.allT _ a w (.notT j (.andF g _ left _))) =>
    some (neg g :: neg j :: pos (E.plug w 0 a) :: pos U :: C,left)
  | _,_ => none

/-- The exact branch proof itself must check. Comparing an independently
satisfying tree with goal formula or Repr never discharges the actual branch. -/
def guardOK (kit : NatKit) (W : WitnessWanted) (tree : CutTree) (m : Mark) : Bool := Id.run do
  let w := W.body
  let C := bracket w.parent.names w.context w.endQ
  let r := W.guardQuery
  let some g := m.guardJob | return false
  let some (roof,t) := actualGuard C r.rule tree | return false
  if roof ≠ r.goal ∨ g.request ≠ r ∨ t.check r.context.length roof = false then return false
  match variableKey r.witness with
  | some key =>
    let some i := keyIndex key (guardKeys r.context) | return false
    let atOld := r.prefixLen + i
    return decide (key.sort = r.sort ∧ roof[atOld]? = some (pos r.negative) ∧
      g.basis = .variable key atOld ∧ t = embed (StockCanonicalSpec.identity r.negative roof))
  | none =>
    let some expected := kit r | return false
    return decide (r.sort = .nat ∧ g.basis = .finiteNatKit ∧ t = expected)

structure Node where
  scope : Frame
  ctx : Ctx
  src : Site
  dst : Site
  proof : Pf
  tree : CutTree

def Node.arms (n : Node) : Option (List Wanted) := do
  let F := n.scope
  let c := n.ctx
  let s := n.src
  let t := n.dst
  let p := n.proof
  match p with
  | .cut _ _ _ =>
    let l ← cutRecipe F c s t p 0
    let r ← cutRecipe F c s t p 1
    return [l,r]
  | .wkL _ _ | .wkR _ _ | .ctrL _ | .ctrR _ | .unfocusL _ _ | .unfocusR _ _ =>
    let a ← structuralRecipe F c s t p
    return [a]
  | .negL _ | .negR _ | .andL1 _ _ | .andL2 _ _ | .impR _ =>
    let a ← logical F c s t p 0
    return [a]
  | .andR _ _ | .impL _ _ | .orL _ _ =>
    let l ← logical F c s t p 0
    let r ← logical F c s t p 1
    return [l,r]
  | .orR1 _ _ | .orR2 _ _ =>
    let a ← orInjectRecipe F c s t p
    return [a]
  | .allR _ _ _ _ | .exL _ _ _ _ =>
    let a ← eigenRecipe F c s t p
    return [a]
  | .allL _ _ _ _ | .exR _ _ _ _ =>
    let a ← specializes F c s t p
    return [a.body]
  | .id _ | .botL => some []
  | _ => none

def stepTo (W : Wanted) (t : Seen) : Node :=
  ⟨W.inner,W.innerCtx,W.sourcePath ++ [W.arc.formArc.arm],
    W.targetPath ++ W.arc.formArc.thinPath ++ [0],W.authoredChild,t.child⟩

def leafOK (n : Node) (q : Seq) (m : Mark) : Bool :=
  let C := bracket n.scope.names n.ctx q
  let shared := decide (m.pfPath = n.src ∧ m.targetPath = n.dst ∧
    m.scope = n.scope.scope ∧ m.arcs = [] ∧ m.guardJob = none)
  match n.proof with
  | .id a => shared && decide (m.head = .plain .ident ∧
    n.tree = embed (StockCanonicalSpec.identity (canonical n.scope a) C))
  | .botL => shared && decide (m.head = .plain .bot ∧ n.tree = .bot)
  | _ => false

def checkGuard (kit : NatKit) (n : Node) (m : Mark) : Bool :=
  match n.proof with
  | .allL _ _ _ _ | .exR _ _ _ _ =>
    match specializes n.scope n.ctx n.src n.dst n.proof with
    | some W => guardOK kit W n.tree m
    | none => false
  | _ => m.guardJob.isNone

/-- Marks are consumed exactly in original source preorder. Two source
arms use the actual separate target children. No lookup by formula or
trusted End event; no marks can trail the actual final proof. -/
def walk (kit : NatKit) (fuel : Nat) (n : Node) (tape : List Mark) :
    Option (List Mark) :=
  match fuel,tape with
  | fuel+1,m::tail => do
    let q ← infer n.ctx n.proof
    let children ← n.arms
    if m.arcs.length ≠ children.length then none
    else
      match children with
      | [] => if leafOK n q m then some tail else none
      | [a] => do
        let r ← audit a n.tree m
        if checkGuard kit n m then walk kit fuel (stepTo a r) tail else none
      | [a,b] => do
        let r ← audit a n.tree m
        let s ← audit b n.tree m
        if checkGuard kit n m then
          let next ← walk kit fuel (stepTo a r) tail
          walk kit fuel (stepTo b s) next
        else none
      | _ => none
  | _,_ => none
termination_by structural fuel

def checkedAuditor (kit : NatKit) (c : Ctx) (p : Pf)
    (tree : CutTree) (tape : List Mark) : Bool :=
  match infer c p with
  | none => false
  | some q =>
    tree.audit c.length (translate c q) &&
      decide (walk kit (StockLogicalBase.sourceHeight p) ⟨root,c,[],[],p,tree⟩ tape = some [])

end StockCanonicalArcAll
