import SourceProofTransport.Source.StockLogicalPayload

/-! Unrun independent incidence checker. It never calls the emitter; its
input is a source-owned recipe and an actual target subtree. The lookup
theorem is about exact positions, not formula membership or runtime use. -/
namespace StockCanonicalArc
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockLogicalInput23
open StockLogicalBase (Arc older keepL keepR contracted unfocused physical)
open StockNominalShells (bracket G B allBody exBody)

inductive Op where
  | cutL (a : E) | cutR (a : E)
  | notT (a : E) | notF (a : E)
  | andT (a b : E) | andF1 (a b : E) | andF2 (a b : E)
  | allT (s : Nat) (a w : E) | fresh (s : Nat) (a : E) (n : Nat)
  deriving DecidableEq, Repr

def Op.principal : Op → Option Signed
  | .cutL _ | .cutR _ => none
  | .notT a => some (pos (.neg a))
  | .notF a => some (neg (.neg a))
  | .andT a b => some (pos (.conj a b))
  | .andF1 a b | .andF2 a b => some (neg (.conj a b))
  | .allT s a _ => some (pos (.all s a))
  | .fresh s a _ => some (neg (.all s a))

def Op.localOK (k : Nat) (C : Br) : Op → Bool
  | .cutL a | .cutR a => decide (a.kind k [] = some .fm)
  | .allT s _ w => decide (w.kind k [] = some (.obj s))
  | .fresh _ _ n => decide (bound C ≤ n)
  | _ => true

structure Seen where
  steps : List (Op × Br)
  roof : Br
  ordered : Br
  child : CutTree

def pushSeen (o : Op) (C : Br) (s : Seen) : Seen :=
  {s with steps := (o,C) :: s.steps}

/-- Follow real literal constructors and rebuild their actual input
brackets. Stops at the selected Thin, not at any convertible child. -/
def read (C : Br) (p : CutTree) (path : Site) : Option Seen :=
  match path with
  | [] => match p with
    | .thin R q => some ⟨[],C,R,q⟩
    | _ => none
  | i :: is =>
    match i,p with
    | 0,.cut a q _ => (read (neg a :: C) q is).map (pushSeen (.cutL a) C)
    | 1,.cut a _ q => (read (pos a :: C) q is).map (pushSeen (.cutR a) C)
    | 0,.notT a q => (read (neg a :: C) q is).map (pushSeen (.notT a) C)
    | 0,.notF a q => (read (pos a :: C) q is).map (pushSeen (.notF a) C)
    | 0,.andT a b q => (read (pos a :: pos b :: C) q is).map (pushSeen (.andT a b) C)
    | 0,.andF a b q _ => (read (neg a :: C) q is).map (pushSeen (.andF1 a b) C)
    | 1,.andF a b _ q => (read (neg b :: C) q is).map (pushSeen (.andF2 a b) C)
    | 0,.allT s a w q =>
      (read (pos (E.plug w 0 a) :: C) q is).map (pushSeen (.allT s a w) C)
    | 0,.fresh s a n q =>
      (read (neg (E.plug (.p s n) 0 a) :: C) q is).map (pushSeen (.fresh s a n) C)
    | _,_ => none
termination_by structural path

structure Hop where
  op : Op
  principal : Option Nat
  deriving DecidableEq, Repr

def matchHop (k : Nat) (e : Hop) (a : Op × Br) : Bool :=
  decide (e.op = a.1) && a.1.localOK k a.2 &&
    match e.principal,a.1.principal with
    | none,none => true
    | some j,some f => decide (a.2[j]? = some f)
    | _,_ => false

/-- Relations have one index per ordered occurrence. Repeated positions
are legal only when the independently computed telescope says so. -/
inductive RowsAt (C : Br) : List Nat → Br → Prop where
  | nil : RowsAt C [] []
  | cons {i is a rs} : C[i]? = some a → RowsAt C is rs →
      RowsAt C (i::is) (a::rs)

def rowsOK (C : Br) : List Nat → Br → Bool
  | [],[] => true
  | i::is,a::rs => decide (C[i]? = some a) && rowsOK C is rs
  | _,_ => false

theorem rowsOK_iff (C : Br) (is : List Nat) (rs : Br) :
    rowsOK C is rs = true ↔ RowsAt C is rs := by
  induction is generalizing rs with
  | nil =>
    cases rs with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons a rs =>
      constructor
      · intro h; cases h
      · intro h; cases h
  | cons i is ih =>
    cases rs with
    | nil =>
      constructor
      · intro h; cases h
      · intro h; cases h
    | cons a rs =>
      constructor
      · intro h
        have t := Bool.and_eq_true_iff.mp h
        exact .cons (of_decide_eq_true t.1) ((ih rs).mp t.2)
      · intro h
        cases h with
        | cons loc rest =>
          exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true loc,(ih rs).mpr rest⟩

def guardIndex (c : Ctx) (n : Nat) : GuardOrigin → Option Nat
  | .old t => (keyIndex t (guardKeys c)).map (n + ·)
  | .introAt i => if i < n then some i else none

def formIndex (c : Ctx) (q : Seq) (n : Nat)
    (r : StockLogicalBase.Origin) : Option Nat := do
  let good := match r with
    | .introduced i => decide (i < n)
    | .old .left i => decide (i < q.ant.length)
    | .old .right i => decide (i < q.suc.length)
  if good then some (physical c q n r) else none

def incidence (c : Ctx) (q : Seq) (a : ScopeArc) : Option (List Nat) := do
  let n := a.formArc.added.length
  let gr ← a.guards.mapM (fun r => guardIndex c n r.origin)
  let ls ← a.formArc.lhs.mapM (formIndex c q n)
  let rs ← a.formArc.rhs.mapM (formIndex c q n)
  return gr ++ ls ++ rs

structure Wanted where
  sourcePath : Site
  targetPath : Site
  head : Head
  parent : Frame
  inner : Frame
  context : Ctx
  innerCtx : Ctx
  endQ : Seq
  innerQ : Seq
  authoredChild : Pf
  arc : ScopeArc
  reads : List Hop

def roofOK (W : Wanted) (C : Br) (t : Seen) : Bool :=
  let a := W.arc.formArc
  let R := bracket W.inner.names W.innerCtx W.innerQ
  decide (t.roof = a.added ++ C ∧ t.ordered = R) &&
    decide (t.steps.length = W.reads.length) &&
    (W.reads.zip t.steps).all (fun (x,y) => matchHop W.context.length x y) &&
    decide (W.arc.childScope = W.inner.scope) &&
    decide (W.arc.guards.map GuardRoute.childKey = guardKeys W.innerCtx) &&
    decide (a.lhs.length = W.innerQ.ant.length ∧ a.rhs.length = W.innerQ.suc.length)

def originOK (W : Wanted) (m : Mark) : Bool :=
  let a := W.arc.formArc
  decide (m.pfPath = W.sourcePath ∧ m.targetPath = W.targetPath ∧
    m.head = W.head ∧ m.scope = W.parent.scope ∧ m.arcs[a.arm]? = some W.arc)

def audit (W : Wanted) (tree : CutTree) (m : Mark) : Option Seen := do
  let C := bracket W.parent.names W.context W.endQ
  let t ← read C tree W.arc.formArc.thinPath
  let is ← incidence W.context W.endQ W.arc
  if originOK W m && roofOK W C t && rowsOK t.roof is t.ordered
  then some t else none

/-- Extracts the actual traversed target leaf and the exact canonical
coordinates. It does not approve Wanted itself: only an independent
authored recipe below (or its theorem-backed extension) may supply it. -/
theorem auditIncidence {W : Wanted} {tree : CutTree} {m : Mark} {t : Seen}
    (h : audit W tree m = some t) :
    let C := bracket W.parent.names W.context W.endQ
    read C tree W.arc.formArc.thinPath = some t ∧
      originOK W m = true ∧ roofOK W C t = true ∧
      ∃ is, incidence W.context W.endQ W.arc = some is ∧ RowsAt t.roof is t.ordered := by
  dsimp only [audit] at h
  let C := bracket W.parent.names W.context W.endQ
  change (do
    let u ← read C tree W.arc.formArc.thinPath
    let is ← incidence W.context W.endQ W.arc
    if originOK W m && roofOK W C u && rowsOK u.roof is u.ordered
    then some u else none) = some t at h
  cases r : read C tree W.arc.formArc.thinPath with
  | none => simp [r] at h
  | some u =>
    cases x : incidence W.context W.endQ W.arc with
    | none => simp [r,x] at h
    | some is =>
      simp only [r,x] at h
      change (if (originOK W m && roofOK W C u && rowsOK u.roof is u.ordered) = true
        then some u else none) = some t at h
      split at h
      · rename_i guard
        injection h with eq
        subst t
        have pair := Bool.and_eq_true_iff.mp guard
        have left := Bool.and_eq_true_iff.mp pair.1
        refine ⟨?_,left.1,left.2,is,?_,(rowsOK_iff _ _ _).mp pair.2⟩
        · first | exact r | rfl
        · first | exact x | rfl
      · simp at h

def wantPlain (F : Frame) (c : Ctx) (src dst : Site) (q r : Seq) (p : Pf)
    (h : StockLogicalBase.Head) (a : Arc) (ops : List Hop) : Wanted :=
  ⟨src,dst,.plain h,F,F,c,c,q,r,p,⟨a,oldGuards c,F.scope⟩,ops⟩

/-- Non-binder executable constructors of the independent recipe.
They use the authored Pf and its independently inferred sequent,
never the renderer's Plan or the supplied mark. -/
def cutRecipe (F : Frame) (c : Ctx) (src dst : Site) (p : Pf) (arm : Nat) :
    Option Wanted := do
  let .cut a l r := p | none
  let q ← infer c p
  let t := form F.names a
  match arm with
  | 0 =>
    let s ← infer c l
    let e : Arc := ⟨0,[0],[neg t],keepL s,.introduced 0 :: older .right 0 s.suc.tail.length⟩
    return wantPlain F c src dst q s l .cut e [⟨.cutL t,none⟩]
  | 1 =>
    let s ← infer c r
    let e : Arc := ⟨1,[1],[pos t],.introduced 0 :: older .left 0 s.ant.tail.length,keepR s⟩
    return wantPlain F c src dst q s r .cut e [⟨.cutR t,none⟩]
  | _ => none

def structuralRecipe (F : Frame) (c : Ctx) (src dst : Site) (p : Pf) :
    Option Wanted := do
  let q ← infer c p
  match p with
  | .wkL _ p =>
    let r ← infer c p
    return wantPlain F c src dst q r p .weakenL
      ⟨0,[],[],older .left 1 r.ant.length,keepR r⟩ []
  | .wkR _ p =>
    let r ← infer c p
    return wantPlain F c src dst q r p .weakenR
      ⟨0,[],[],keepL r,older .right 1 r.suc.length⟩ []
  | .ctrL p =>
    let r ← infer c p
    return wantPlain F c src dst q r p .contractL
      ⟨0,[],[],contracted .left r.ant.length,keepR r⟩ []
  | .ctrR p =>
    let r ← infer c p
    return wantPlain F c src dst q r p .contractR
      ⟨0,[],[],keepL r,contracted .right r.suc.length⟩ []
  | .unfocusL i p =>
    let r ← infer c p
    return wantPlain F c src dst q r p .unfocusL
      ⟨0,[],[],unfocused .left i r.ant.length,keepR r⟩ []
  | .unfocusR i p =>
    let r ← infer c p
    return wantPlain F c src dst q r p .unfocusR
      ⟨0,[],[],keepL r,unfocused .right i r.suc.length⟩ []
  | _ => none

def orInjectRecipe (F : Frame) (c : Ctx) (src dst : Site) (p : Pf) :
    Option Wanted := do
  let q ← infer c p
  let a ← q.suc.head?
  let .or l r := a | none
  let (h,j,d) ← (match p with
    | .orR1 _ p => some (StockLogicalBase.Head.orR1,0,p)
    | .orR2 _ p => some (StockLogicalBase.Head.orR2,1,p)
    | _ => none)
  let s ← infer c d
  let l' := form F.names l
  let r' := form F.names r
  let selected := if j = 0 then l' else r'
  let k := E.conj (.neg l') (.neg r')
  let hd := physical c q 0 (.old .right 0)
  let e : Arc :=
    ⟨0,[0,0,0],[neg selected,pos (.neg l'),pos (.neg r'),pos k],
      keepL s,.introduced 0 :: older .right 1 s.suc.tail.length⟩
  return wantPlain F c src dst q s d h e
    [⟨.notF k,some hd⟩,⟨.andT (.neg l') (.neg r'),some 0⟩,⟨.notT selected,some j⟩]

/-- Independent genuinely eigen-bearing recipes. The nominal and Fresh
roof are reconstructed from the original signed parent, not the mark.
Its full binder-generation key includes the independently supplied source
ancestor path. -/
def eigenRecipe (F : Frame) (c : Ctx) (src dst : Site) (p : Pf) : Option Wanted := do
  let q ← infer c p
  let C := bracket F.names c q
  match p with
  | .allR s a _ p =>
    let d := c.push s
    let r ← infer d p
    let h := form (RichGentzen.enter F.names s) a
    let n := bound C
    let u := E.p s.level n
    let e := F.enter ⟨src,s,n⟩
    let b := B h u
    let g := G s u
    let k := E.conj g (.neg b)
    let f : Arc :=
      ⟨0,[0,0,0,0],[neg b,pos g,pos (.neg b),pos k,neg (.neg k)],
        keepL r,.introduced 0 :: older .right 1 r.suc.tail.length⟩
    let hd := physical c q 0 (.old .right 0)
    return ⟨src,dst,.allR,F,e,c,d,q,r,p,⟨f,openedGuards c s 1,e.scope⟩,
      [⟨.fresh s.level (allBody s h) n,some hd⟩,⟨.notF k,some 0⟩,
        ⟨.andT g (.neg b),some 0⟩,⟨.notT b,some 1⟩]⟩
  | .exL s a _ p =>
    let d := c.push s
    let r ← infer d p
    let h := form (RichGentzen.enter F.names s) a
    let U := E.all s.level (.neg (exBody s h))
    let n := bound (neg U :: C)
    let u := E.p s.level n
    let e := F.enter ⟨src,s,n⟩
    let b := B h u
    let g := G s u
    let j := E.conj g b
    let f : Arc := ⟨0,[0,0,0,0],[pos g,pos b,pos j,neg (.neg j),neg U],
      .introduced 1 :: older .left 1 r.ant.tail.length,keepR r⟩
    let hd := physical c q 0 (.old .left 0)
    return ⟨src,dst,.exL,F,e,c,d,q,r,p,⟨f,openedGuards c s 0,e.scope⟩,
      [⟨.notT U,some hd⟩,⟨.fresh s.level (.neg (exBody s h)) n,some 0⟩,
        ⟨.notF j,some 0⟩,⟨.andT g b,some 0⟩]⟩
  | _ => none

end StockCanonicalArc
#print axioms StockCanonicalArc.rowsOK_iff
#print axioms StockCanonicalArc.auditIncidence
