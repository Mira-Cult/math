import GuardedSequentEditor.Interaction.Math

set_option warningAsError true

namespace StockLazyUnifiedCell
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockReadyMath (Zig rootBeta)
open StockIndexedCutTree.Full (ILine)

universe u

/-! This is one delayed-code machine, not one datatype per rule.
Lexical code frames F and ambient observation frames C are independent.
A source backend supplies Code, never a total realization. -/
mutual
inductive Cell (Code : Frame → Type u) (k : Nat) (C : Frame) : Signed → Type u where
  | neutral {m : Signed} {r : Role} : Read C r m → Cell Code k C m
  | clos {a : E} {F : Frame} {r : Role} :
      Code (⟨r,neg a⟩::F) → Env Code k C F → Cell Code k C (pos a)
  | pair {a b : E} : Cell Code k C (pos a) → Cell Code k C (pos b) → Cell Code k C (pos (.conj a b))
  | split {a b : E} {F : Frame} {l r : Role} :
      Code (⟨l,pos a⟩::⟨r,pos b⟩::F) → Env Code k C F → Cell Code k C (neg (.conj a b))
  | family {s n : Nat} {a : E} {F : Frame} {r : Role} :
      bound (bracket F) ≤ n → a.roof ≤ n →
      Code (⟨r,neg (E.plug (.p s n) 0 a)⟩::F) → Env Code k C F → Cell Code k C (pos (.all s a))
  | deny {a : E} : Cell Code k C (neg a) → Cell Code k C (pos (.neg a))
  | affirm {a : E} : Cell Code k C (pos a) → Cell Code k C (neg (.neg a))
  | negOut {a : E} : Cell Code k C (pos (.neg a)) → Cell Code k C (neg a)
  | posOut {a : E} : Cell Code k C (neg (.neg a)) → Cell Code k C (pos a)
  | specOut {s : Nat} {a : E} (t : E) :
      t.kind k [] = some (.obj s) → Cell Code k C (pos (.all s a)) → Cell Code k C (pos (E.plug t 0 a))
  | request {s : Nat} {a : E} (t : E) :
      t.kind k [] = some (.obj s) → Cell Code k C (neg (E.plug t 0 a)) → Cell Code k C (neg (.all s a))
  | line {a b : E} : ILine k C a b → Cell Code k C (pos (.eq a b))
  | takeLine {a b : E} : Kont Code k C a b → Cell Code k C (neg (.eq a b))
  | stop : Cell Code k C (neg .bot)
  | castP {a b : E} {n : Nat} : Zig rootBeta a b n → Cell Code k C (pos a) → Cell Code k C (pos b)
  | castN {a b : E} {n : Nat} : Zig rootBeta a b n → Cell Code k C (neg a) → Cell Code k C (neg b)

inductive Env (Code : Frame → Type u) (k : Nat) (C : Frame) : Frame → Type u where
  | nil : Env Code k C []
  | cons {F : Frame} {r : Row} : Cell Code k C r.sign → Env Code k C F → Env Code k C (r::F)

inductive Kont (Code : Frame → Type u) (k : Nat) (C : Frame) : E → E → Type u where
  | use {x y : E} : Cell Code k C (neg (.eq x y)) → Kont Code k C x y
  | refute (x : E) : Kont Code k C (.succ x) .zero
  | sym {x y : E} : Kont Code k C y x → Kont Code k C x y
  | succ {x y : E} : Kont Code k C (.succ x) (.succ y) → Kont Code k C x y
  | inj {x y : E} : Kont Code k C x y → Kont Code k C (.succ x) (.succ y)
  | transL {x y z : E} {F : Frame} :
      ILine k F y z → Env Code k C F → Kont Code k C x z → Kont Code k C x y
  | transR {x y z : E} : ILine k C x y → Kont Code k C x z → Kont Code k C y z
  | addL {x y a b : E} {F : Frame} :
      ILine k F a b → Env Code k C F → Kont Code k C (.add x a) (.add y b) → Kont Code k C x y
  | addR {x y a b : E} :
      ILine k C x y → Kont Code k C (.add x a) (.add y b) → Kont Code k C a b
  | mulL {x y a b : E} {F : Frame} :
      ILine k F a b → Env Code k C F → Kont Code k C (.mul x a) (.mul y b) → Kont Code k C x y
  | mulR {x y a b : E} :
      ILine k C x y → Kont Code k C (.mul x a) (.mul y b) → Kont Code k C a b
end

variable {Code : Frame → Type u}

def Env.read {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : Env Code k C F) (q : Read F r m) : Cell Code k C m := by
  cases g with
  | nil => have h := q.hit; simp at h
  | @cons f row p t =>
    rcases q with ⟨i,hit⟩
    cases i with
    | zero =>
      have eq : row = ⟨r,m⟩ := Option.some.inj hit
      cases eq
      exact p
    | succ i => exact read t ⟨i,hit⟩
termination_by structural g

def Env.pull {k : Nat} {C F D : Frame} (g : Env Code k C F) : ThinMap F D → Env Code k C D
  | .nil => .nil
  | .cons p rest => .cons (g.read p) (g.pull rest)

mutual
def Cell.lift {k : Nat} {C : Frame} {m : Signed} (v : Cell Code k C m) (b : Row) :
    Cell Code k (b::C) m :=
  match v with
  | .neutral r => .neutral (StockReadyMath.liftRead r b)
  | .clos T g => .clos T (g.lift b)
  | .pair u w => .pair (u.lift b) (w.lift b)
  | .split T g => .split T (g.lift b)
  | .family h j T g => .family h j T (g.lift b)
  | .deny q => .deny (q.lift b)
  | .affirm q => .affirm (q.lift b)
  | .negOut q => .negOut (q.lift b)
  | .posOut q => .posOut (q.lift b)
  | .specOut t h q => .specOut t h (q.lift b)
  | .request t h q => .request t h (q.lift b)
  | .line e => .line (StockReadyAll.lineLift e b)
  | .takeLine j => .takeLine (j.lift b)
  | .stop => .stop
  | .castP z q => .castP z (q.lift b)
  | .castN z q => .castN z (q.lift b)
termination_by structural v

def Env.lift {k : Nat} {C F : Frame} (g : Env Code k C F) (b : Row) : Env Code k (b::C) F :=
  match g with
  | .nil => .nil
  | .cons q t => .cons (q.lift b) (t.lift b)
termination_by structural g

def Kont.lift {k : Nat} {C : Frame} {x y : E} (j : Kont Code k C x y) (b : Row) : Kont Code k (b::C) x y :=
  match j with
  | .use p => .use (p.lift b)
  | .refute x => .refute x
  | .sym q => .sym (q.lift b)
  | .succ q => .succ (q.lift b)
  | .inj q => .inj (q.lift b)
  | .transL d g q => .transL d (g.lift b) (q.lift b)
  | .transR d q => .transR (StockReadyAll.lineLift d b) (q.lift b)
  | .addL d g q => .addL d (g.lift b) (q.lift b)
  | .addR d q => .addR (StockReadyAll.lineLift d b) (q.lift b)
  | .mulL d g q => .mulL d (g.lift b) (q.lift b)
  | .mulR d q => .mulR (StockReadyAll.lineLift d b) (q.lift b)
termination_by structural j
end

def Env.seed {k : Nat} (C : Frame) : Env Code k C C :=
  match C with
  | [] => .nil
  | r::C => .cons (.neutral ⟨0,rfl⟩) ((Env.seed C).lift r)


end StockLazyUnifiedCell
