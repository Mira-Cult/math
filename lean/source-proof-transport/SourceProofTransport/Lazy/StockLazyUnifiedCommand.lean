import GuardedSequentEditor.Interaction.Command
import SourceProofTransport.Lazy.StockLazyUnifiedCell

set_option warningAsError true

namespace StockLazyUnifiedCommand
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockReadyMath (Zig rootBeta betaSeed)
open StockIndexedCutTree.Full (ILine ITree)
open StockLazyUnifiedCell

universe u

variable {Code : Frame → Type u}

def Cmd.picture {k : Nat} {C : Frame} (c : Cmd Code k C)
    (f : ∀ {F}, Code F → StockReadyAll.SourceTree k F) : StockReadyAll.Cmd k C :=
  match c with
  | .exec p g => .exec (f p) (g.picture f)
  | .play p q z => .play (p.picture f) (q.picture f) z
  | .arith l g j => .arith l (g.picture f) (j.picture f)
  | .retLine l j => .retLine l (j.picture f)

def Instr.picture {k : Nat} {F : Frame} (p : Instr Code k F)
    (f : ∀ {D}, Code D → StockReadyAll.SourceTree k D) : StockReadyAll.SourceTree k F :=
  match p with
  | .thin t K => .thin t (f K)
  | .cut a l r h L T => .cut a l r h (f L) (f T)
  | .andT a b l r h K => .andT a b l r h (f K)
  | .andF a b l r h L T => .andF a b l r h (f L) (f T)
  | .fresh s a n r h w K => .fresh s a n r h w (f K)
  | .notT a r h K => .notT a r h (f K)
  | .notF a r h K => .notF a r h (f K)
  | .allT s a t r h w K => .allT s a t r h w (f K)
  | .betaT s a t r h K => .betaT s a t r h (f K)
  | .betaF s a t r h K => .betaF s a t r h (f K)
  | .bot h => .bot h
  | .ident x y p q => .ident x y p q
  | .clashE d h => .clashE d h
  | .impossible x d => .impossible x d

/-- Reuse the real Ready syntax where already published. This does
only one constructor reveal; other code backends can provide the
same typed instruction without constructing a complete Ready tree. -/
def readyHead {k : Nat} {F : Frame} (p : StockReadyAll.SourceTree k F)
    (f : ∀ {D}, StockReadyAll.SourceTree k D → Code D) : Instr Code k F :=
  match p with
  | .thin t K => .thin t (f K)
  | .cut a l r h L T => .cut a l r h (f L) (f T)
  | .andT a b l r h K => .andT a b l r h (f K)
  | .andF a b l r h L T => .andF a b l r h (f L) (f T)
  | .fresh s a n r h w K => .fresh s a n r h w (f K)
  | .notT a r h K => .notT a r h (f K)
  | .notF a r h K => .notF a r h (f K)
  | .allT s a t r h w K => .allT s a t r h w (f K)
  | .betaT s a t r h K => .betaT s a t r h (f K)
  | .betaF s a t r h K => .betaF s a t r h (f K)
  | .bot h => .bot h
  | .ident x y p q => .ident x y p q
  | .clashE d h => .clashE d h
  | .impossible x d => .impossible x d

theorem sourceInstruction {k : Nat} {C F : Frame} (p : Instr Code k F)
    (g : Env Code k C F) (f : ∀ {D}, Code D → StockReadyAll.SourceTree k D) :
    StockReadyAll.step (.exec (p.picture f) (g.picture f)) = .go ((exec p g).picture f) := by
  cases p <;> simp only [StockReadyAll.step,StockReadyAll.execStep,Instr.picture,exec,Cmd.picture,
    Cell.picture,Env.picture,Kont.picture,pullPicture,readPicture]
    
theorem readyRoundTrip {k : Nat} {F : Frame} (p : StockReadyAll.SourceTree k F)
    (into : ∀ {D}, StockReadyAll.SourceTree k D → Code D)
    (out : ∀ {D}, Code D → StockReadyAll.SourceTree k D)
    (identity : ∀ {D} (q : StockReadyAll.SourceTree k D), out (into q) = q) :
    (readyHead p into).picture out = p := by
  cases p <;> simp only [readyHead,Instr.picture,identity]

#print axioms sourceInstruction
#print axioms readyRoundTrip
end StockLazyUnifiedCommand
