import SourceProofTransport.Lazy.StockLazyRouteEnv
import GuardedSequentEditor.SourceHead.Terminal

set_option warningAsError true

namespace StockLazyTerminal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal




def Formation.enter {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    (p : Formation R k F u) (e : StockReadyAll.Env k C F) : StockReadyAll.Cmd k C :=
  match p with
  | .bot _ q => .play (e.read q) .stop (.nil E.bot)
  | .ident _ _ a b _ => .play (e.read a) (e.read b) (.nil _)

theorem bot_enter {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    {r : Role} (own : u.source.cursor.proof = .botL) (q : Read F r (pos E.bot))
    (e : StockReadyAll.Env k C F) :
    StockReadyAll.step (.exec (.bot q) e) = .go ((Formation.bot own q).enter e) := rfl

theorem identity_neutral {k : Nat} {C : Frame} {A : E} {r s : Role}
    (l : Read C r (pos A)) (r : Read C s (neg A)) :
    StockReadyAll.step (.play (.neutral l) (.neutral r) (.nil A) : StockReadyAll.Cmd k C) =
      .identity l r := rfl

#print axioms prepare
#print axioms bot_enter
end StockLazyTerminal
