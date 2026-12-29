import GuardedSequentEditor.Interaction.Cell
import SourceProofTransport.Lazy.StockLazySourceSafe

set_option warningAsError true

namespace StockLazyUnifiedCell
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockReadyMath (Zig rootBeta)
open StockIndexedCutTree.Full (ILine)

universe u

variable {Code : Frame → Type u}

/- A projection is used only in theorems. It is not a value demanded
by a closure shift or lookup, nor an assumption of a global provider. -/
mutual
def Cell.picture {k : Nat} {C : Frame} {m : Signed}
    (v : Cell Code k C m) (emit : ∀ {F}, Code F → StockReadyAll.SourceTree k F) :
    StockReadyAll.Value k C m :=
  match v with
  | .neutral r => .neutral r
  | .clos T g => .suspend (emit T) (g.picture emit)
  | .pair p q => .pair (p.picture emit) (q.picture emit)
  | .split K g => .split (emit K) (g.picture emit)
  | .family h j T g => .family h j (emit T) (g.picture emit)
  | .deny p => .deny (p.picture emit)
  | .affirm p => .affirm (p.picture emit)
  | .negOut p => .negOut (p.picture emit)
  | .posOut q => .posOut (q.picture emit)
  | .specOut t h q => .specOut t h (q.picture emit)
  | .request t h q => .request t h (q.picture emit)
  | .line d => .line d
  | .takeLine j => .takeLine (j.picture emit)
  | .stop => .stop
  | .castP z q => .castP z (q.picture emit)
  | .castN z q => .castN z (q.picture emit)
termination_by structural v

def Env.picture {k : Nat} {C F : Frame} (g : Env Code k C F)
    (emit : ∀ {D}, Code D → StockReadyAll.SourceTree k D) : StockReadyAll.Env k C F :=
  match g with
  | .nil => .nil
  | .cons v t => .cons (v.picture emit) (t.picture emit)
termination_by structural g

def Kont.picture {k : Nat} {C : Frame} {x y : E} (j : Kont Code k C x y)
    (emit : ∀ {F}, Code F → StockReadyAll.SourceTree k F) : StockReadyAll.LineK k C x y :=
  match j with
  | .use p => .use (p.picture emit)
  | .refute x => .refute x
  | .sym q => .sym (q.picture emit)
  | .succ q => .succ (q.picture emit)
  | .inj q => .inj (q.picture emit)
  | .transL d g q => .transL d (g.picture emit) (q.picture emit)
  | .transR d q => .transR d (q.picture emit)
  | .addL d g q => .addL d (g.picture emit) (q.picture emit)
  | .addR d q => .addR d (q.picture emit)
  | .mulL d g q => .mulL d (g.picture emit) (q.picture emit)
  | .mulR d q => .mulR d (q.picture emit)
termination_by structural j
end

theorem readPicture {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : Env Code k C F) (p : Read F r m) (f : ∀ {D}, Code D → StockReadyAll.SourceTree k D) :
    (g.read p).picture f = (g.picture f).read p := by
  cases g with
  | nil => have h := p.hit; simp at h
  | @cons D row v t =>
    rcases p with ⟨i,hit⟩
    cases i with
    | zero =>
      have same : row = ⟨r,m⟩ := Option.some.inj hit
      cases same; rfl
    | succ i => exact readPicture t ⟨i,hit⟩ f
termination_by structural g

theorem pullPicture {k : Nat} {C F D : Frame} (g : Env Code k C F) (p : ThinMap F D)
    (f : ∀ {D}, Code D → StockReadyAll.SourceTree k D) :
    (g.pull p).picture f = (g.picture f).pull p := by
  induction p with
  | nil => rfl
  | @cons role m D rd tl ih =>
    change StockReadyAll.Env.cons (r:=⟨role,m⟩) ((g.read rd).picture f) ((g.pull tl).picture f) =
      StockReadyAll.Env.cons (r:=⟨role,m⟩) ((g.picture f).read rd) ((g.picture f).pull tl)
    rw [readPicture,ih]

#print axioms readPicture
#print axioms pullPicture
end StockLazyUnifiedCell
