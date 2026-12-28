import GuardedSequentEditor.SourceHead.Terminal
import GuardedSequentEditor.Interaction.Command

set_option autoImplicit false
namespace GuardedSequentEditor.SourceHead
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal
open StockLazyUnifiedCommand StockLazyUnifiedCell
open StockReadyMath (Zig)

inductive Selected (R : Root) (k : Nat) (F : Frame) (u : Handle R k F) where
  | shell : Shell R k F → Selected R k F u
  | terminal : StockLazyTerminal.Formation R k F u → Selected R k F u

/-- The actual authored cut and right-conjunction branches of originalHead,
and actual terminal preparation. Unsupported source heads are not fabricated. -/
def select {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (u : Handle R k F) :
    Option (Selected R k F u) :=
  match tag : u.source.cursor.proof with
  | .cut a L K => some (.shell (reveal
      (.cut a L K tag (cutInput (tag ▸ u.source.checked))) hk))
  | .andR L K => some (.shell (reveal
      (.andR L K tag (andInput (tag ▸ u.source.checked))) hk))
  | _ => (StockLazyTerminal.prepare u).map Selected.terminal

/-- Exact shellHead branch construction; view is the supplied embedding
corresponding to the original Code.view constructor. -/
def shellInstruction {R : Root} {k : Nat} {F : Frame} {Code : Frame → Type}
    (view : ∀ {D}, View R k D → Code D) (s : Shell R k F) : Instr Code k F :=
  match s with
  | .cut a l r w L K => .cut a l r w (view L) (view K)
  | .andF a b l r w L K => .andF a b l r w (view L) (view K)

/-- Exact thinView constructor case; the original authored code injection
is left as a parameter, not replaced by a new whole Code grammar. -/
def viewInstruction {R : Root} {k : Nat} {F : Frame} {Code : Frame → Type}
    (authored : ∀ {D}, Handle R k D → Code D) (v : View R k F) : Instr Code k F :=
  .thin v.pull (authored v.h)

/-- One immediate command, given a successfully selected original head.
There is no evaluator of unsupported code or total next/price theorem. -/
def enter {R : Root} {k : Nat} {F C : Frame} {Code : Frame → Type}
    {u : Handle R k F} (view : ∀ {D}, View R k D → Code D)
    (s : Selected R k F u) (g : Env Code k C F) : Cmd Code k C :=
  match s with
  | .shell sh => exec (shellInstruction view sh) g
  | .terminal (.bot _ q) => exec (.bot q) g
  | .terminal (.ident _ _ a b _) => .play (g.read a) (g.read b) (.nil _)

#print axioms StockLazyShellLocal.reveal
#print axioms select
#print axioms enter
end GuardedSequentEditor.SourceHead
