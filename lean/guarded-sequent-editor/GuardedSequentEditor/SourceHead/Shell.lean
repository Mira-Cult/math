import GuardedSequentEditor.Draft.Root
import GuardedSequentEditor.Interaction.Math

set_option autoImplicit true
set_option warningAsError true
namespace StockLazyShellLocal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor moveWith nominal Binder)
structure CutInput (c : Ctx) (a : Fm) (L R : Pf) (q : Seq) where
  ant : List Fm
  suc : List Fm
  root : q = ⟨ant,suc⟩
  pivot : a.wf c = true
  left : infer c L = some ⟨ant,a::suc⟩
  right : infer c R = some ⟨a::ant,suc⟩

def cutInput {c : Ctx} {a : Fm} {L R : Pf} {q : Seq}
    (h : infer c (.cut a L R) = some q) : CutInput c a L R q := by
  cases le : infer c L with
  | none => simp [infer,le] at h
  | some u =>
    cases re : infer c R with
    | none => simp [infer,re] at h
    | some v =>
      rcases u with ⟨g,d⟩
      rcases v with ⟨g',d'⟩
      cases d with
      | nil => simp [infer,le,re] at h
      | cons x d =>
        cases g' with
        | nil => simp [infer,le,re] at h
        | cons y g' =>
          simp only [infer,le,re,OpenWf.needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at h
          obtain ⟨w,⟨⟨⟨ex,ey⟩,eg⟩,ed⟩,hq⟩ := h
          subst x y g d
          exact ⟨g',d',hq.symm,w,le,re⟩

structure AndInput (c : Ctx) (L R : Pf) (q : Seq) where
  ant : List Fm
  suc : List Fm
  lhs : Fm
  rhs : Fm
  root : q = ⟨ant,.and lhs rhs::suc⟩
  left : infer c L = some ⟨ant,lhs::suc⟩
  right : infer c R = some ⟨ant,rhs::suc⟩

def andInput {c : Ctx} {L R : Pf} {q : Seq}
    (h : infer c (.andR L R) = some q) : AndInput c L R q := by
  cases le : infer c L with
  | none => simp [infer,le] at h
  | some u =>
    cases re : infer c R with
    | none => simp [infer,re] at h
    | some v =>
      rcases u with ⟨g,d⟩
      rcases v with ⟨g',d'⟩
      cases d with
      | nil => simp [infer,le,re] at h
      | cons x d =>
        cases d' with
        | nil => simp [infer,le,re] at h
        | cons y d' =>
          simp only [infer,le,re,OpenWf.needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at h
          obtain ⟨⟨eg,ed⟩,hq⟩ := h
          subst g' d'
          exact ⟨g,d,x,y,hq.symm,le,re⟩

structure View (R : Root) (k : Nat) (C : Frame) where
  canonical : Frame
  h : Handle R k canonical
  pull : ThinMap C canonical

inductive Shell (R : Root) (k : Nat) (F : Frame) where
  | cut (a : E) (l r : Role) :
      a.kind k [] = some .fm →
      View R k (⟨l,neg a⟩::F) → View R k (⟨r,pos a⟩::F) → Shell R k F
  | andF {p : Role} (a b : E) (l r : Role) :
      Read F p (neg (.conj a b)) →
      View R k (⟨l,neg a⟩::F) → View R k (⟨r,neg b⟩::F) → Shell R k F

/-- The exact closest v2 comparison, for arbitrary later realizations.
These are not inputs to Origin, Handle, View, or Shell creation. -/
def View.plug {R : Root} {k : Nat} {F : Frame} (v : View R k F)
    (p : StockIndexedCutTree.Full.ITree k v.canonical) :
    StockIndexedCutTree.Full.ITree k F := .thin v.pull p

def Thin.select {C : Frame} : (F : Frame) → (slot : Nat → Nat) →
    (∀ i < F.length, C[slot i]? = F[i]?) → ThinMap C F
  | [],_,_ => .nil
  | x::xs,slot,here =>
      .cons ⟨slot 0,here 0 (by simp)⟩
        (Thin.select xs (fun n => slot (n+1)) (fun n h =>
          here (n+1) (by simpa using h)))

def Thin.rehost {C D F : Frame} (f : ∀ {r s}, Read D r s → Read C r s) :
    ThinMap D F → ThinMap C F
  | .nil => .nil
  | .cons p q => .cons (f p) (Thin.rehost f q)

def Thin.identity (F : Frame) : ThinMap F F :=
  Thin.select F id (fun _ _ => rfl)

def Thin.front {C F : Frame} (x : Row) (t : ThinMap C F) : ThinMap (x::C) F :=
  Thin.rehost (fun h => StockReadyMath.liftRead h x) t

def Thin.swapRead {C : Frame} {r : Role} {s : Signed} (x y : Row)
    (h : Read (y::x::C) r s) : Read (x::y::C) r s := by
  rcases h with ⟨i,hi⟩
  cases i with
  | zero => exact ⟨1,hi⟩
  | succ i =>
    cases i with
    | zero => exact ⟨0,hi⟩
    | succ i => exact ⟨i+2,hi⟩

def Thin.rotate (x : Row) (L D : Frame) : ThinMap (x::(L++D)) (L++x::D) :=
  match L with
  | [] => Thin.identity (x::D)
  | y::ys => .cons ⟨1,rfl⟩ (Thin.rehost (Thin.swapRead x y) (Thin.front y (Thin.rotate x ys D)))

def Thin.drop (x : Row) (L D : Frame) : ThinMap (L++x::D) (L++D) :=
  match L with
  | [] => Thin.front x (Thin.identity D)
  | y::ys => .cons ⟨0,rfl⟩ (Thin.front y (Thin.drop x ys D))

def Thin.find {C D : Frame} {r : Role} {s : Signed}
    (m : ThinMap C D) (z : Read D r s) : Read C r s := by
  cases m with
  | nil =>
    have h := z.hit
    simp at h
  | @cons a b E h m =>
    rcases z with ⟨i,hit⟩
    cases i with
    | zero =>
      have eq : (⟨a,b⟩ : Row) = ⟨r,s⟩ := Option.some.inj hit
      cases eq
      exact h
    | succ i => exact Thin.find m ⟨i,hit⟩
termination_by structural m

def Thin.thenDo {C D F : Frame} (p : ThinMap C D) (q : ThinMap D F) : ThinMap C F :=
  Thin.rehost (Thin.find p) q

def childCursor (u : Cursor) (arm : Nat) (below : Site) (p : Pf) : Cursor :=
  ⟨u.ctx,u.sourcePath ++ [arm],u.targetPath ++ below ++ [0],p,u.binders⟩

def Handle.child {R : Root} {k : Nat} {F G : Frame}
    (u : Handle R k F) (b : Nat) (code : Cursor)
    (hop : moveWith (fun _ => some u.source.header) u.source.cursor b = some code)
    (q : Seq) (chk : infer code.ctx code.proof = some q)
    (kind : code.ctx.length = k) (frame : bracket G = hdr (u.source.kid b code hop q chk))
    (sorted : well k (bracket G) = true) : Handle R k G :=
  ⟨u.source.kid b code hop q chk,kind,frame,sorted⟩

theorem wellPull {k : Nat} {C D : Frame} (m : ThinMap C D)
    (w : well k (bracket C) = true) : well k (bracket D) = true :=
  well_iff.mpr (fun a h => well_iff.mp w a (m.subset h))

theorem wellMore {k : Nat} {F : Frame} (w : well k (bracket F) = true) {m : Signed}
    (mw : match m with | .pos a | .neg a => OK k [] a .fm) (r : Role) :
    well k (bracket (⟨r,m⟩::F)) = true := by
  apply well_iff.mpr
  intro b h
  simp only [StockIndexedCutTree.ITree.bracket_cons,List.mem_cons] at h
  rcases h with rfl|h
  · exact mw
  · exact well_iff.mp w b h

def sideG (u : Cursor) : Br := StockNominalShells.guardsAt (nominal u.binders) u.ctx
def sideL (u : Cursor) (g : List Fm) : Br := g.map (fun a => pos (form (nominal u.binders) a))
def sideR (u : Cursor) (d : List Fm) : Br := d.map (fun a => neg (form (nominal u.binders) a))

/-- Branch maps are PR on ordered row addresses; no role is reconstructed
from print. Left Cut inserts after guards+antecedent, right after guards. -/
def revealCut {root : Root} {k : Nat} {G P D : Frame} (u : Handle root k (G++P++D))
    (a : Fm) (L R : Pf) (tag : u.source.cursor.proof = .cut a L R)
    (I : CutInput u.source.cursor.ctx a L R u.source.header)
    (l r : Role) (wf : (form (nominal u.source.cursor.binders) a).kind k [] = some .fm)
    (gEq : bracket G = sideG u.source.cursor)
    (pEq : bracket P = sideL u.source.cursor I.ant)
    (dEq : bracket D = sideR u.source.cursor I.suc) :
    Shell root k (G++P++D) := by
  let A := form (nominal u.source.cursor.binders) a
  let lx : Row := ⟨l,neg A⟩
  let rx : Row := ⟨r,pos A⟩
  let lt := Thin.rotate lx (G++P) D
  let rt : ThinMap (rx::(G++P++D)) (G++rx::(P++D)) := by
    simpa only [List.append_assoc] using Thin.rotate rx G (P++D)
  have wt : OK k [] A .fm := OK.ofCheck wf
  let cl := childCursor u.source.cursor 0 [0] L
  let cr := childCursor u.source.cursor 1 [1] R
  have clStep : moveWith (fun _ => some u.source.header) u.source.cursor 0 = some cl := by
    simp only [moveWith,tag]
    rfl
  have crStep : moveWith (fun _ => some u.source.header) u.source.cursor 1 = some cr := by
    simp only [moveWith,tag]
    rfl
  refine .cut A l r wf ⟨_,u.child 0 cl clStep _ I.left u.height ?_ ?_,lt⟩
    ⟨_,u.child 1 cr crStep _ I.right u.height ?_ ?_,rt⟩
  · change bracket ((G++P)++lx::D) =
      StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx ⟨I.ant,a::I.suc⟩
    simp only [bracketApp,StockIndexedCutTree.ITree.bracket_cons]
    change (bracket G ++ bracket P) ++ neg A :: bracket D = _
    rw [gEq,pEq,dEq]
    simp [StockNominalShells.bracket,sideG,sideL,sideR,A]
  · exact wellPull lt (wellMore u.sorted wt l)
  · change bracket (G++rx::(P++D)) =
      StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx ⟨a::I.ant,I.suc⟩
    simp only [bracketApp,StockIndexedCutTree.ITree.bracket_cons]
    change bracket G ++ pos A :: (bracket P ++ bracket D) = _
    rw [gEq,pEq,dEq]
    simp [StockNominalShells.bracket,sideG,sideL,sideR,A]
  · exact wellPull rt (wellMore u.sorted wt r)

def revealAnd {root : Root} {k : Nat} {P D : Frame} {focus : Role}
    (u : Handle root k (P++⟨focus,neg (E.conj A B)⟩::D))
    (L R : Pf) (tag : u.source.cursor.proof = .andR L R)
    (I : AndInput u.source.cursor.ctx L R u.source.header)
    (l r : Role)
    (aEq : A = form (nominal u.source.cursor.binders) I.lhs)
    (bEq : B = form (nominal u.source.cursor.binders) I.rhs)
    (pEq : bracket P = sideG u.source.cursor ++ sideL u.source.cursor I.ant)
    (dEq : bracket D = sideR u.source.cursor I.suc) :
    Shell root k (P++⟨focus,neg (E.conj A B)⟩::D) := by
  let f : Row := ⟨focus,neg (E.conj A B)⟩
  let lx : Row := ⟨l,neg A⟩
  let rx : Row := ⟨r,neg B⟩
  let h : Read (P++f::D) focus (neg (E.conj A B)) := ⟨P.length, by simp [f]⟩
  let route (x : Row) : ThinMap (x::(P++f::D)) (P++x::D) := by
    refine Thin.thenDo (Thin.rotate x P (f::D)) ?_
    simpa only [List.append_assoc,List.singleton_append] using Thin.drop f (P++[x]) D
  have wo := well_iff.mp u.sorted _ h.mem
  have operands : OK k [] A .fm ∧ OK k [] B .fm := by
    cases wo with
    | conj wa wb => exact ⟨wa,wb⟩
  let cl := childCursor u.source.cursor 0 [0] L
  let cr := childCursor u.source.cursor 1 [1] R
  have clStep : moveWith (fun _ => some u.source.header) u.source.cursor 0 = some cl := by
    simp only [moveWith,tag]
    rfl
  have crStep : moveWith (fun _ => some u.source.header) u.source.cursor 1 = some cr := by
    simp only [moveWith,tag]
    rfl
  refine .andF A B l r h ⟨_,u.child 0 cl clStep _ I.left u.height ?_ ?_,route lx⟩
    ⟨_,u.child 1 cr crStep _ I.right u.height ?_ ?_,route rx⟩
  · change bracket (P++lx::D) =
      StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx ⟨I.ant,I.lhs::I.suc⟩
    simp only [bracketApp,StockIndexedCutTree.ITree.bracket_cons]
    change bracket P ++ neg A :: bracket D = _
    rw [pEq,dEq]
    exact congrArg (fun x : E => sideG u.source.cursor ++ sideL u.source.cursor I.ant ++ neg x :: sideR u.source.cursor I.suc) aEq
  · exact wellPull (route lx) (wellMore u.sorted operands.1 l)
  · change bracket (P++rx::D) =
      StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx ⟨I.ant,I.rhs::I.suc⟩
    simp only [bracketApp,StockIndexedCutTree.ITree.bracket_cons]
    change bracket P ++ neg B :: bracket D = _
    rw [pEq,dEq]
    exact congrArg (fun x : E => sideG u.source.cursor ++ sideL u.source.cursor I.ant ++ neg x :: sideR u.source.cursor I.suc) bEq
  · exact wellPull (route rx) (wellMore u.sorted operands.2 r)

end StockLazyShellLocal
