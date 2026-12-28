import GuardedSequentEditor.Interaction.Cell


set_option warningAsError true

namespace StockLazyUnifiedCommand
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockReadyMath (Zig rootBeta betaSeed)
open StockIndexedCutTree.Full (ILine ITree)
open StockLazyUnifiedCell

universe u

inductive Instr (Code : Frame → Type u) (k : Nat) : Frame → Type u where
  | thin {F D : Frame} : ThinMap F D → Code D → Instr Code k F
  | cut {F : Frame} (a : E) (l r : Role) : a.kind k [] = some .fm →
      Code (⟨l,neg a⟩::F) → Code (⟨r,pos a⟩::F) → Instr Code k F
  | andT {F : Frame} {role : Role} (a b : E) (l r : Role) : Read F role (pos (.conj a b)) →
      Code (⟨l,pos a⟩::⟨r,pos b⟩::F) → Instr Code k F
  | andF {F : Frame} {role : Role} (a b : E) (l r : Role) : Read F role (neg (.conj a b)) →
      Code (⟨l,neg a⟩::F) → Code (⟨r,neg b⟩::F) → Instr Code k F
  | fresh {F : Frame} {role : Role} (s : Nat) (a : E) (n : Nat) (r : Role) :
      Read F role (neg (.all s a)) → bound (bracket F) ≤ n →
      Code (⟨r,neg (E.plug (.p s n) 0 a)⟩::F) → Instr Code k F
  | notT {F : Frame} {role : Role} (a : E) (r : Role) : Read F role (pos (.neg a)) →
      Code (⟨r,neg a⟩::F) → Instr Code k F
  | notF {F : Frame} {role : Role} (a : E) (r : Role) : Read F role (neg (.neg a)) →
      Code (⟨r,pos a⟩::F) → Instr Code k F
  | allT {F : Frame} {role : Role} (s : Nat) (a t : E) (r : Role) : Read F role (pos (.all s a)) →
      t.kind k [] = some (.obj s) → Code (⟨r,pos (E.plug t 0 a)⟩::F) → Instr Code k F
  | betaT {F : Frame} {role : Role} (s : Nat) (a t : E) (r : Role) :
      Read F role (pos (.ap (.abs s a) t)) → Code (⟨r,pos (E.plug t 0 a)⟩::F) → Instr Code k F
  | betaF {F : Frame} {role : Role} (s : Nat) (a t : E) (r : Role) :
      Read F role (neg (.ap (.abs s a) t)) → Code (⟨r,neg (E.plug t 0 a)⟩::F) → Instr Code k F
  | bot {F : Frame} {r : Role} : Read F r (pos .bot) → Instr Code k F
  | ident {F : Frame} {l r : Role} (x y : E) : Read F l (pos (.ap x y)) →
      Read F r (neg (.ap x y)) → Instr Code k F
  | clashE {F : Frame} {x y : E} {r : Role} : ILine k F x y →
      Read F r (neg (.eq x y)) → Instr Code k F
  | impossible {F : Frame} (x : E) : ILine k F (.succ x) .zero → Instr Code k F

inductive Cmd (Code : Frame → Type u) (k : Nat) (C : Frame) : Type u where
  | exec {F : Frame} : Code F → Env Code k C F → Cmd Code k C
  | play {a b : E} {n : Nat} : Cell Code k C (pos a) → Cell Code k C (neg b) →
      Zig rootBeta a b n → Cmd Code k C
  | arith {F : Frame} {x y : E} : ILine k F x y → Env Code k C F → Kont Code k C x y → Cmd Code k C
  | retLine {x y : E} : ILine k C x y → Kont Code k C x y → Cmd Code k C

variable {Code : Frame → Type u}

/-- Unfold precisely the present instruction. The executable does not
touch any child code; each child is a typed closure as appropriate. -/
def exec {k : Nat} {C F : Frame} (p : Instr Code k F) (g : Env Code k C F) : Cmd Code k C :=
  match p with
  | .thin map K => .exec K (g.pull map)
  | .cut _ _ _ _ L T => .exec T (.cons (.clos L g) g)
  | .andT a b _ _ h K => .play (g.read h) (.split K g) (.nil (E.conj a b))
  | .andF a b _ _ h L T => .play (.pair (.clos L g) (.clos T g)) (g.read h) (.nil (E.conj a b))
  | .fresh s a _ _ h hf K => .play (.family hf (RichGentzen.Internal.room h.mem hf) K g)
      (g.read h) (.nil (E.all s a))
  | .notT _ _ h K => .exec K (.cons (.negOut (g.read h)) g)
  | .notF _ _ h K => .exec K (.cons (.posOut (g.read h)) g)
  | .allT _ _ t _ h hf K => .exec K (.cons (.specOut t hf (g.read h)) g)
  | .betaT _ _ _ _ h K => .exec K (.cons (.castP betaSeed (g.read h)) g)
  | .betaF _ _ _ _ h K => .exec K (.cons (.castN betaSeed (g.read h)) g)
  | .bot h => .play (g.read h) .stop (.nil E.bot)
  | .ident a b h j => .play (g.read h) (g.read j) (.nil (E.ap a b))
  | .clashE l h => .arith l g (.use (g.read h))
  | .impossible x l => .arith l g (.refute x)


end StockLazyUnifiedCommand
