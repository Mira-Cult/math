import GuardedSequentEditor.Patch.RouteCore

/-! One route-effect table on the already extracted source zipper Frame.
Child syntax, source arm and pushed context are inherited from the actual
split/index/childCtx (not a second backward inference table). The extra
metadata is exactly the target stencil suffix and nominal opening. -/
set_option autoImplicit false
namespace GuardedSequentEditor.Automation.Route
open Z3Source
open RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope (Cursor Binder nominal move moveWith)
open StockNominalShells (bracket exBody)
open LaverNativeSourcePatch (Frame split fill split_sound index childCtx)

inductive Opening where
  | universal (s : SortTy)
  | existential (s : SortTy) (body : Fm)

structure Effect where
  tail : Site
  opening : Option Opening

def effect : Frame → Effect
  | .wkL _ | .wkR _ | .ctrL | .ctrR | .unfocusL _ | .unfocusR _ => ⟨[],none⟩
  | .cutLeft .. | .andRLeft _ | .negL | .negR | .andL1 _ | .andL2 _ => ⟨[0],none⟩
  | .cutRight .. | .andRRight _ => ⟨[1],none⟩
  | .impLLeft _ => ⟨[0,0],none⟩
  | .impLRight _ | .orLRight _ => ⟨[0,1,0],none⟩
  | .orLLeft _ | .impR | .orR1 _ | .orR2 _ => ⟨[0,0,0],none⟩
  | .allL .. => ⟨[0,0,1,0],none⟩
  | .exR .. => ⟨[0,0,0,1],none⟩
  | .allR s _ _ => ⟨[0,0,0,0],some (.universal s)⟩
  | .exL s a _ => ⟨[0,0,0,0],some (.existential s a)⟩

def Effect.suffix (e : Effect) : Site := e.tail ++ [0]

/-- Preserve the actual original append association for ordinary moves;
the eigen constructors use the original flat suffix. -/
def Effect.target (e : Effect) (p : Site) : Site :=
  match e.opening with
  | none => p ++ e.tail ++ [0]
  | some _ => p ++ e.suffix

theorem Effect.target_eq (e : Effect) (p : Site) : e.target p = p ++ e.suffix := by
  cases h : e.opening <;> simp [Effect.target,Effect.suffix,h,List.append_assoc]

def Effect.delta (e : Effect) : Nat := if e.opening.isSome then 1 else 0

/-- Uses a cached actual source header only at an eigen opening, exactly
as the original moveWith does. It preserves the original nominal roof
formula (existential opening includes its own negative guard head). -/
def Effect.binders (e : Effect) (cached : Unit → Option Seq) (c : Cursor) :
    Option (List Binder) :=
  match e.opening with
  | none => some c.binders
  | some (.universal s) => do
      let q ← cached ()
      let n := bound (bracket (nominal c.binders) c.ctx q)
      pure (c.binders ++ [⟨c.sourcePath,s,n⟩])
  | some (.existential s a) => do
      let q ← cached ()
      let ν := nominal c.binders
      let U := E.all s.level (.neg (exBody s (form (RichGentzen.enter ν s) a)))
      let n := bound (neg U :: bracket ν c.ctx q)
      pure (c.binders ++ [⟨c.sourcePath,s,n⟩])

def moveFrame (cached : Unit → Option Seq) (c : Cursor) (f : Frame) (child : Pf) :
    Option Cursor :=
  let e := effect f
  (e.binders cached c).map fun bs =>
    ⟨childCtx c.ctx f,c.sourcePath ++ [index f],e.target c.targetPath,child,bs⟩

/-- The single syntax/arm exactness bridge. No cached header cases or
downstream nominal/source proof obligations are enumerated here. -/
theorem moveWithMetadata (cached : Unit → Option Seq) (c : Cursor) (arm : Nat) :
    moveWith cached c arm =
      (split c.proof arm).bind (fun f => moveFrame cached c f.1 f.2) := by
  rcases c with ⟨ctx,src,dst,p,bs⟩
  cases p <;> cases arm with
  | zero => first | rfl | cases q : cached () <;> simp [moveWith,split,moveFrame,Effect.binders,Effect.target,Effect.suffix,effect,index,childCtx,q]
  | succ arm => cases arm <;> rfl

theorem Effect.bindersLength {e : Effect} {cached : Unit → Option Seq} {c : Cursor}
    {bs : List Binder} (h : e.binders cached c = some bs) :
    bs.length = c.binders.length + e.delta := by
  cases b : e.opening with
  | none =>
      simp [Effect.binders,b] at h
      subst bs
      simp [Effect.delta,b]
  | some spec =>
      cases spec <;> cases q : cached () <;>
        simp [Effect.binders,b,q] at h <;> subst bs <;> simp [Effect.delta,b]

/-- Exact computed metadata packet for one successful old route. A caller
does not supply a contextual equality or guessed target address. -/
structure Receipt (cached : Unit → Option Seq) (c : Cursor) (arm : Nat) where
  frame : Frame
  child : Pf
  next : Cursor
  splitEq : split c.proof arm = some (frame,child)
  moved : moveFrame cached c frame child = some next

def issue (cached : Unit → Option Seq) (c : Cursor) (arm : Nat) :
    Option (Receipt cached c arm) :=
  match e : split c.proof arm with
  | none => none
  | some (f,p) =>
    match h : moveFrame cached c f p with
    | none => none
    | some d => some ⟨f,p,d,e,h⟩

theorem Receipt.original {cached : Unit → Option Seq} {c : Cursor} {arm : Nat}
    (r : Receipt cached c arm) : moveWith cached c arm = some r.next := by
  rw [moveWithMetadata,r.splitEq]
  exact r.moved

def Receipt.ofMove {cached : Unit → Option Seq} {c d : Cursor} {arm : Nat}
    (h : moveWith cached c arm = some d) : Receipt cached c arm := by
  rw [moveWithMetadata] at h
  cases e : split c.proof arm with
  | none => simp [e] at h
  | some pair =>
    rcases pair with ⟨f,p⟩
    exact ⟨f,p,d,e,by simpa [e,Option.bind] using h⟩

theorem Receipt.ofMove_next {cached : Unit → Option Seq} {c d : Cursor} {arm : Nat}
    (h : moveWith cached c arm = some d) : (Receipt.ofMove h).next = d := by
  have orig := (Receipt.ofMove h).original
  exact Option.some.inj (orig.symm.trans h)

theorem Receipt.fields {cached : Unit → Option Seq} {c : Cursor} {arm : Nat}
    (r : Receipt cached c arm) :
    r.next.ctx = childCtx c.ctx r.frame ∧ r.next.proof = r.child ∧
    r.next.sourcePath = c.sourcePath ++ [arm] ∧
    r.next.targetPath = c.targetPath ++ (effect r.frame).suffix ∧
    r.next.binders.length = c.binders.length + (effect r.frame).delta := by
  obtain ⟨bs,h,e⟩ := Option.map_eq_some_iff.mp r.moved
  have armEq := (split_sound r.splitEq).2
  rw [←e,armEq]
  exact ⟨rfl,rfl,rfl,Effect.target_eq _ _,Effect.bindersLength h⟩

theorem Receipt.scoped {cached : Unit → Option Seq} {c : Cursor} {arm : Nat}
    (r : Receipt cached c arm) :
    StockIndexedSourceScopedRoute.scopedChild (c.ctx,c.proof) arm =
      some (r.next.ctx,r.next.proof) := by
  obtain ⟨origin,idx⟩ := split_sound r.splitEq
  have exactScope := GuardedSequentEditor.Patch.scopedFill c.ctx r.frame r.child
  rw [origin,idx] at exactScope
  rw [r.fields.1,r.fields.2.1]
  exact exactScope

/-- Original NominalPush.eigenCount definition, separated from its large
roof proof closure. The equation follows by inspecting the already
extracted Frame, not recasing original Pf and the selected arm. -/
def sourceEigen : Pf → Nat
  | .allR .. | .exL .. => 1
  | _ => 0

theorem effectEigen (f : Frame) (p : Pf) :
    (effect f).delta = sourceEigen (fill f p) := by
  cases f <;> rfl

theorem Receipt.binderCount {cached : Unit → Option Seq} {c : Cursor} {arm : Nat}
    (r : Receipt cached c arm) :
    r.next.binders.length = c.binders.length + sourceEigen c.proof := by
  rw [r.fields.2.2.2.2,effectEigen,(split_sound r.splitEq).1]

/-- Reusable original theorem-shaped endpoints from one route receipt. -/
theorem moveWithScopedVia {c d : Cursor} {arm : Nat} {cached : Unit → Option Seq}
    (h : moveWith cached c arm = some d) :
    StockIndexedSourceScopedRoute.scopedChild (c.ctx,c.proof) arm = some (d.ctx,d.proof) := by
  let r := Receipt.ofMove h
  simpa only [r,Receipt.ofMove_next h] using r.scoped

theorem binderCountVia {c d : Cursor} {arm : Nat} (h : move c arm = some d) :
    d.binders.length = c.binders.length + sourceEigen c.proof := by
  let r := Receipt.ofMove h
  simpa only [r,Receipt.ofMove_next h] using r.binderCount

#print axioms moveWithMetadata
#print axioms moveWithScopedVia
#print axioms binderCountVia
end GuardedSequentEditor.Automation.Route
