import SourceProofTransport.Indexed.StockIndexedCutForkGate

/-! Ordered multi-hole contexts over the full indexed tree. A structural
rehost keeps the bound used by literal Fresh fixed; a raw embedding alone
does not have this property. Thin protects the exact roof below it. -/
namespace StockIndexedCutTree.Full.Graft

open RichGentzen RichGentzen.Internal RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame Read ThinMap bracket)
open StockIndexedCutTree.AndGate (Reindex)
open StockIndexedCutForkGate (underHead)

structure RoofMap (C D : Frame) where
  indices : Reindex C D
  sameBound : bound (bracket C) = bound (bracket D)

def RoofMap.cons {C D : Frame} (m : RoofMap C D) (a : Row) : RoofMap (a::C) (a::D) :=
  ⟨underHead a m.indices, by
    cases a with
    | mk r s => cases s <;> simp [bound,m.sameBound]⟩

theorem RoofMap.fresh {C D : Frame} (m : RoofMap C D) {n : Nat}
    (h : bound (bracket C) ≤ n) : bound (bracket D) ≤ n := m.sameBound ▸ h

def lineMove {k C D x y} (m : RoofMap C D) : ILine k C x y → ILine k D x y
  | .hyp x y h => .hyp x y (m.indices.read h)
  | .refl x h => .refl x h
  | .sym d => .sym (lineMove m d)
  | .trans d e => .trans (lineMove m d) (lineMove m e)
  | .succ d => .succ (lineMove m d)
  | .add d e => .add (lineMove m d) (lineMove m e)
  | .mul d e => .mul (lineMove m d) (lineMove m e)
  | .inj x y d => .inj x y (lineMove m d)
  | .addZ x h => .addZ x h
  | .addS x y h j => .addS x y h j
  | .mulZ x h => .mulZ x h
  | .mulS x y h j => .mulS x y h j

@[simp] theorem lineMove_erase {k C D x y} (m : RoofMap C D) (d : ILine k C x y) :
    (lineMove m d).erase = d.erase := by
  induction d <;> simp_all [lineMove,ILine.erase]

def treeMove {k C D} (m : RoofMap C D) : ITree k C → ITree k D
  | .bot h => .bot (m.indices.read h)
  | .ident x y h j => .ident x y (m.indices.read h) (m.indices.read j)
  | .clashE d h => .clashE (lineMove m d) (m.indices.read h)
  | .impossible x d => .impossible x (lineMove m d)
  | .notT a b h u => .notT a b (m.indices.read h) (treeMove (m.cons ⟨b,neg a⟩) u)
  | .notF a b h u => .notF a b (m.indices.read h) (treeMove (m.cons ⟨b,pos a⟩) u)
  | .andT a b l r h u =>
    .andT a b l r (m.indices.read h) (treeMove ((m.cons ⟨r,pos b⟩).cons ⟨l,pos a⟩) u)
  | .andF a b l r h u v =>
    .andF a b l r (m.indices.read h)
      (treeMove (m.cons ⟨l,neg a⟩) u) (treeMove (m.cons ⟨r,neg b⟩) v)
  | .allT s a t b h ht u =>
    .allT s a t b (m.indices.read h) ht (treeMove (m.cons ⟨b,pos (E.plug t 0 a)⟩) u)
  | .fresh s a n b h hn u =>
    .fresh s a n b (m.indices.read h) (m.fresh hn)
      (treeMove (m.cons ⟨b,neg (E.plug (.p s n) 0 a)⟩) u)
  | .betaT s a t b h u =>
    .betaT s a t b (m.indices.read h) (treeMove (m.cons ⟨b,pos (E.plug t 0 a)⟩) u)
  | .betaF s a t b h u =>
    .betaF s a t b (m.indices.read h) (treeMove (m.cons ⟨b,neg (E.plug t 0 a)⟩) u)
  | .thin route u => .thin (m.indices.thin route) u
  | .cut a l r h u v =>
    .cut a l r h (treeMove (m.cons ⟨l,neg a⟩) u) (treeMove (m.cons ⟨r,pos a⟩) v)

@[simp] theorem treeMove_erase {k C D} (m : RoofMap C D) (u : ITree k C) :
    (treeMove m u).erase = u.erase := by
  induction u generalizing D <;> simp_all [treeMove,ITree.erase]

inductive Move : Frame → Frame → Type where
  | keep {C} : Move C C
  | shift {C D} : RoofMap C D → Move C D

def Move.tree {k C D} : Move C D → ITree k C → ITree k D
  | .keep,u => u
  | .shift q,u => treeMove q u

@[simp] theorem Move.erase_tree {k C D} (m : Move C D) (u : ITree k C) :
    (m.tree u).erase = u.erase := by
  cases m <;> simp [Move.tree]

/-- The constructors of a proof context are precisely the non-leaf
constructors of Full.ITree. No context contains a host proof callback. -/
inductive One (k : Nat) : Frame → Frame → Type where
  | notT {C r} (a : E) (b : Role) : Read C r (pos (.neg a)) → One k (⟨b,neg a⟩::C) C
  | notF {C r} (a : E) (b : Role) : Read C r (neg (.neg a)) → One k (⟨b,pos a⟩::C) C
  | andT {C r} (a b : E) (l m : Role) : Read C r (pos (.conj a b)) →
      One k (⟨l,pos a⟩::⟨m,pos b⟩::C) C
  | allT {C r} (s : Nat) (a t : E) (b : Role) :
      Read C r (pos (.all s a)) → t.kind k [] = some (.obj s) → One k (⟨b,pos (E.plug t 0 a)⟩::C) C
  | fresh {C r} (s : Nat) (a : E) (n : Nat) (b : Role) :
      Read C r (neg (.all s a)) → bound (bracket C) ≤ n →
      One k (⟨b,neg (E.plug (.p s n) 0 a)⟩::C) C
  | betaT {C r} (s : Nat) (a t : E) (b : Role) : Read C r (pos (.ap (.abs s a) t)) →
      One k (⟨b,pos (E.plug t 0 a)⟩::C) C
  | betaF {C r} (s : Nat) (a t : E) (b : Role) : Read C r (neg (.ap (.abs s a) t)) →
      One k (⟨b,neg (E.plug t 0 a)⟩::C) C
  | thin {C F} : ThinMap C F → One k F C

def One.wrap {k C D} : One k C D → ITree k C → ITree k D
  | .notT a b h => .notT a b h
  | .notF a b h => .notF a b h
  | .andT a b l m h => .andT a b l m h
  | .allT s a t b h ht => .allT s a t b h ht
  | .fresh s a n b h hn => .fresh s a n b h hn
  | .betaT s a t b h => .betaT s a t b h
  | .betaF s a t b h => .betaF s a t b h
  | .thin t => .thin t

def One.shift {k F C D} (m : RoofMap C D) : One k F C → Σ G, One k G D × Move F G
  | .notT a b h => ⟨_,.notT a b (m.indices.read h),.shift (m.cons ⟨b,neg a⟩)⟩
  | .notF a b h => ⟨_,.notF a b (m.indices.read h),.shift (m.cons ⟨b,pos a⟩)⟩
  | .andT a b l r h =>
    ⟨_,.andT a b l r (m.indices.read h),.shift ((m.cons ⟨r,pos b⟩).cons ⟨l,pos a⟩)⟩
  | .allT s a t b h ht =>
    ⟨_,.allT s a t b (m.indices.read h) ht,.shift (m.cons ⟨b,pos (E.plug t 0 a)⟩)⟩
  | .fresh s a n b h hn =>
    ⟨_,.fresh s a n b (m.indices.read h) (m.fresh hn),.shift (m.cons ⟨b,neg (E.plug (.p s n) 0 a)⟩)⟩
  | .betaT s a t b h =>
    ⟨_,.betaT s a t b (m.indices.read h),.shift (m.cons ⟨b,pos (E.plug t 0 a)⟩)⟩
  | .betaF s a t b h =>
    ⟨_,.betaF s a t b (m.indices.read h),.shift (m.cons ⟨b,neg (E.plug t 0 a)⟩)⟩
  | .thin t => ⟨_,.thin (m.indices.thin t),.keep⟩

theorem One.shift_wrap {k F C D} (m : RoofMap C D) (op : One k F C) (u : ITree k F) :
    (op.shift m).2.1.wrap ((op.shift m).2.2.tree u) = treeMove m (op.wrap u) := by
  cases op <;> rfl

inductive Two (k : Nat) : Frame → Frame → Frame → Type where
  | andF {C p} (a b : E) (l r : Role) : Read C p (neg (.conj a b)) →
      Two k (⟨l,neg a⟩::C) (⟨r,neg b⟩::C) C
  | cut {C} (a : E) (l r : Role) : a.kind k [] = some .fm →
      Two k (⟨l,neg a⟩::C) (⟨r,pos a⟩::C) C

def Two.wrap {k F G C} : Two k F G C → ITree k F → ITree k G → ITree k C
  | .andF a b l r h => .andF a b l r h
  | .cut a l r h => .cut a l r h

def Two.shift {k F G C D} (m : RoofMap C D) : Two k F G C →
    Σ F' G', Two k F' G' D × Move F F' × Move G G'
  | .andF a b l r h =>
    ⟨_,_,.andF a b l r (m.indices.read h),.shift (m.cons ⟨l,neg a⟩),.shift (m.cons ⟨r,neg b⟩)⟩
  | .cut a l r h =>
    ⟨_,_,.cut a l r h,.shift (m.cons ⟨l,neg a⟩),.shift (m.cons ⟨r,pos a⟩)⟩

theorem Two.shift_wrap {k F G C D} (m : RoofMap C D) (op : Two k F G C)
    (u : ITree k F) (v : ITree k G) :
    (op.shift m).2.2.1.wrap ((op.shift m).2.2.2.1.tree u) ((op.shift m).2.2.2.2.tree v) =
      treeMove m (op.wrap u v) := by
  cases op <;> rfl

inductive Shape where
  | nil
  | hole (C : Frame)
  | fork (l r : Shape)

def Slots (P : Frame → Type) : Shape → Type
  | .nil => PUnit
  | .hole C => P C
  | .fork a b => Slots P a × Slots P b

inductive Context (k : Nat) : Shape → Frame → Type where
  | hole {C} : Context k (.hole C) C
  | done {C} : ITree k C → Context k .nil C
  | one {S F C} : One k F C → Context k S F → Context k S C
  | two {S T F G C} : Two k F G C → Context k S F → Context k T G → Context k (.fork S T) C

def fill {k S C} : Context k S C → Slots (ITree k) S → ITree k C
  | .hole,b => b
  | .done p,_ => p
  | .one op p,b => op.wrap (fill p b)
  | .two op p q,b => op.wrap (fill p b.1) (fill q b.2)

abbrev Subst (k : Nat) (S : Shape) := Slots (fun C => Σ T, Context k T C) S

def residual {k} : (S : Shape) → Subst k S → Shape
  | .nil,_ => .nil
  | .hole _,f => f.1
  | .fork l r,f => .fork (residual l f.1) (residual r f.2)

def graft {k S C} : Context k S C → (f : Subst k S) → Context k (residual S f) C
  | .hole,f => f.2
  | .done p,_ => .done p
  | .one op p,f => .one op (graft p f)
  | .two op p q,f => .two op (graft p f.1) (graft q f.2)

def subFill {k} : (S : Shape) → (f : Subst k S) → Slots (ITree k) (residual S f) → Slots (ITree k) S
  | .nil,_,_ => PUnit.unit
  | .hole _,f,b => fill f.2 b
  | .fork l r,f,b => (subFill l f.1 b.1,subFill r f.2 b.2)

theorem fill_graft {k S C} (u : Context k S C) (f : Subst k S)
    (b : Slots (ITree k) (residual S f)) :
    fill (graft u f) b = fill u (subFill S f b) := by
  induction u with
  | hole => rfl
  | done u => rfl
  | one op u ih =>
    simp only [graft,fill]
    rw [ih]
  | two op u v ih jh =>
    simp only [graft,fill,subFill]
    rw [ih,jh]

inductive Aligned : Shape → Shape → Type where
  | nil : Aligned .nil .nil
  | hole {C D} : Move C D → Aligned (.hole C) (.hole D)
  | fork {S T U V} : Aligned S U → Aligned T V → Aligned (.fork S T) (.fork U V)

def Aligned.ident : (S : Shape) → Aligned S S
  | .nil => .nil
  | .hole _ => .hole .keep
  | .fork l r => .fork (Aligned.ident l) (Aligned.ident r)

def Aligned.fill {k S T} : Aligned S T → Slots (ITree k) S → Slots (ITree k) T
  | .nil,_ => PUnit.unit
  | .hole m,d => m.tree d
  | .fork f g,d => (f.fill d.1,g.fill d.2)

theorem Aligned.fill_ident {k} (S : Shape) (x : Slots (ITree k) S) :
    (Aligned.ident S).fill x = x := by
  induction S with
  | nil => cases x; rfl
  | hole => rfl
  | fork l r ih jh => cases x; simp [Aligned.ident,Aligned.fill,ih,jh] <;> rfl

structure Shifted {k S C D} (p : Context k S C) (m : Move C D) where
  newShape : Shape
  shifted : Context k newShape D
  holes : Aligned S newShape
  exactFill : ∀ b, fill shifted (holes.fill b) = m.tree (fill p b)

def stay {k S C} (p : Context k S C) : Shifted p (.keep : Move C C) :=
  ⟨_,p,Aligned.ident S,fun b => by rw [Aligned.fill_ident]; rfl⟩

def relocate {k S C D} : (p : Context k S C) → (m : Move C D) → Shifted p m
  | .hole,.keep => stay .hole
  | .hole,.shift m => ⟨_,.hole,.hole (.shift m),fun _ => rfl⟩
  | .done p,.keep => stay (.done p)
  | .done p,.shift m => ⟨_,.done (treeMove m p),.nil,fun _ => rfl⟩
  | .one op p,.keep => stay (.one op p)
  | .one op p,.shift m =>
    let shiftedOp := op.shift m
    let q := relocate p shiftedOp.2.2
    ⟨_,.one shiftedOp.2.1 q.shifted,q.holes,fun b => by
      simp only [fill]
      rw [q.exactFill b]
      exact One.shift_wrap m op (fill p b)⟩
  | .two op p q,.keep => stay (.two op p q)
  | .two op p q,.shift m =>
    let shiftedOp := op.shift m
    let a := relocate p shiftedOp.2.2.2.1
    let b := relocate q shiftedOp.2.2.2.2
    ⟨_,.two shiftedOp.2.2.1 a.shifted b.shifted,.fork a.holes b.holes,fun xy => by
      simp only [fill,Aligned.fill]
      rw [a.exactFill xy.1,b.exactFill xy.2]
      exact Two.shift_wrap m op (fill p xy.1) (fill q xy.2)⟩
termination_by structural p _ => p

theorem fill_relocate {k S C D} (p : Context k S C) (m : Move C D) (b : Slots (ITree k) S) :
    fill (relocate p m).shifted ((relocate p m).holes.fill b) = m.tree (fill p b) :=
  (relocate p m).exactFill b

theorem move_graft_fill {k S C D} (p : Context k S C) (f : Subst k S)
    (m : Move C D) (b : Slots (ITree k) (residual S f)) :
    fill (relocate (graft p f) m).shifted ((relocate (graft p f) m).holes.fill b) =
      fill (relocate p m).shifted ((relocate p m).holes.fill (subFill S f b)) := by
  rw [fill_relocate,fill_relocate,fill_graft]

open StockIndexedCutForkGate (focusedFull)
open StockIndexedCutTree.AndGate (Pick readParent_commutes swapFirst)

theorem focused_move {k C D} (m : RoofMap C D) (u : ITree k C) :
    focusedFull (treeMove m u) = (focusedFull u).map (Pick.rehost m.indices) := by
  cases u <;> try rfl
  case thin p route =>
    simp only [treeMove,focusedFull]
    cases h : focusedFull p with
    | none => rfl
    | some q => simp [Pick.rehost,readParent_commutes]

theorem filled_focus_move {k S C D} (p : Context k S C) (m : RoofMap C D)
    (b : Slots (ITree k) S) :
    focusedFull (fill (relocate p (.shift m)).shifted ((relocate p (.shift m)).holes.fill b)) =
      (focusedFull (fill p b)).map (Pick.rehost m.indices) := by
  rw [fill_relocate]
  exact focused_move m (fill p b)

namespace Smoke
open StockIndexedCutTree.Smoke (old shadow goal child head atom)

def C : Frame := [⟨old,pos atom⟩,⟨shadow,pos atom⟩,⟨goal,neg atom⟩]
def D : Frame := [⟨shadow,pos atom⟩,⟨old,pos atom⟩,⟨goal,neg atom⟩]
def F : Frame := [⟨shadow,pos atom⟩,⟨goal,neg atom⟩]
def shell : Context 2 (.hole F) C :=
  .one (.thin (.cons (r := shadow) ⟨1,rfl⟩ (.cons (r := goal) ⟨2,rfl⟩ .nil))) .hole
def hcopy : ITree 2 F := .ident head .zero (r := shadow) (n := goal) ⟨0,rfl⟩ ⟨1,rfl⟩
def transport : RoofMap C D :=
  ⟨swapFirst ⟨old,pos atom⟩ ⟨shadow,pos atom⟩ [⟨goal,neg atom⟩],rfl⟩

example : (focusedFull (fill shell hcopy)).map (fun w => (w.role,w.selection.slot)) = some (shadow,1) := by decide
example : (focusedFull (fill (relocate shell (.shift transport)).shifted
    ((relocate shell (.shift transport)).holes.fill hcopy))).map
      (fun w => (w.role,w.selection.slot)) = some (shadow,0) := by decide

def freshFrame : Frame := [⟨old,neg (.all 0 .bot)⟩,⟨goal,pos .bot⟩]
def freshNode : ITree 2 freshFrame :=
  .fresh 0 .bot (bound (bracket freshFrame)) child (r := old) ⟨0,rfl⟩ (Nat.le_refl _)
    (.bot (r := goal) ⟨2,rfl⟩)
def higherFrame : Frame := ⟨shadow,pos (.ap (.p 1 100) .zero)⟩::freshFrame

/-- Adding a higher-name row breaks literal Fresh even though every old
signed row is still present. A general weakening must preserve the old
scope under Thin or genuinely alpha-rename. -/
theorem stale_fresh_rejected : freshNode.erase.check 2 (bracket higherFrame) = false := by decide

end Smoke

#print axioms treeMove_erase
#print axioms fill_graft
#print axioms fill_relocate
#print axioms move_graft_fill
#print axioms filled_focus_move
#print axioms Smoke.stale_fresh_rejected
end StockIndexedCutTree.Full.Graft

