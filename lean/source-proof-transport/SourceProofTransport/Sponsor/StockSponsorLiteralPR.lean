import SourceProofTransport.Sponsor.StockSponsorLinePR
import SourceProofTransport.Sponsor.StockSponsorTreeRec

/-!
**Search terms** · exact retained public Tree to Plan |
primitive recursive annotateTree | ordinary first-occurrence lift |
original arithmetic line charges | proof role erasure

This is the ordinary lift of an embedded tree. Where the guard
selector pins an outer pair of reads, only the inner tail uses this lift.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockIndexedCutTree (Frame Row Role Read)
open StockIndexedCutTree.Full (ILine ITree)
open StockIndexedCutTree.Full.Lift (firstRead chooseRead annotateLine annotateTree rewriteLine)
open StockLogicalBase (embed)
open StockIndexedCutTree renaming bracket → rows


def fromTree : Tree → Br → Plan
  | .bot,C => haltAt (firstSlot (pos .bot) C)
  | .clash x y,C => link (firstSlot (pos (.ap x y)) C) (firstSlot (neg (.ap x y)) C)
  | .clashE d,C => .reserve (assembleLine d C
      (.one useLine (.slot (firstSlot (neg (.eq d.ends.1 d.ends.2)) C))))
  | .impossible _ d,C => .reserve (assembleLine d C (.one .stop .unit))
  | .notT a p,C => extend (firstSlot (pos (.neg a)) C) denyOut (fromTree p (neg a::C))
  | .notF a p,C => extend (firstSlot (neg (.neg a)) C) affirmOut (fromTree p (pos a::C))
  | .andT a b p,C => splitAt (firstSlot (pos (.conj a b)) C) (fromTree p (pos a::pos b::C))
  | .andF a b p q,C => offer (firstSlot (neg (.conj a b)) C)
      (fromTree p (neg a::C)) (fromTree q (neg b::C))
  | .allT s a t p,C => extend (firstSlot (pos (.all s a)) C) selectBody
      (fromTree p (pos (E.plug t 0 a)::C))
  | .fresh s a n p,C => family (firstSlot (neg (.all s a)) C)
      (fromTree p (neg (E.plug (.p s n) 0 a)::C))
  | .betaT s a t p,C => aliasAt (firstSlot (pos (.ap (.abs s a) t)) C)
      (fromTree p (pos (E.plug t 0 a)::C))
  | .betaF s a t p,C => aliasAt (firstSlot (neg (.ap (.abs s a) t)) C)
      (fromTree p (neg (E.plug t 0 a)::C))

def treeRules : TreeRec.Rules fromTree where
  botCase C := (Rep.E_bot.Signed_pos.Static_firstSlot C).StockSponsor_haltAt.finish
  clashCase C x y := by simp only [fromTree]; apply Rep.finish; assemble_words
  clashECase C d := by simp only [fromTree]; apply Rep.finish; assemble_words
  impossibleCase C _ d := by simp only [fromTree]; apply Rep.finish; assemble_words
  notTCase C a _ h := (h (a.Signed_neg.cons C)).endWith fun g y =>
    ((a.E_neg.Signed_pos.Static_firstSlot C).via id g).StockSponsor_extend Rep.StockSponsor_denyOut y
  notFCase C a _ h := (h (a.Signed_pos.cons C)).endWith fun g y =>
    ((a.E_neg.Signed_neg.Static_firstSlot C).via id g).StockSponsor_extend Rep.StockSponsor_affirmOut y
  andTCase C a b _ h := (h (a.Signed_pos.cons (b.Signed_pos.cons C))).endWith fun g y =>
    (((a.E_conj b).Signed_pos.Static_firstSlot C).via id g).StockSponsor_splitAt y
  andFCase C a b _ _ h k :=
    (h (a.Signed_neg.cons C)).thenBoth (k (b.Signed_neg.cons C)) fun g y z =>
      (((a.E_conj b).Signed_neg.Static_firstSlot C).via id g).StockSponsor_offer y z
  allTCase C s a t _ h := (h ((t.E_plug (Rep.K 0) a).Signed_pos.cons C)).endWith fun g y =>
    (((s.E_all a).Signed_pos.Static_firstSlot C).via id g).StockSponsor_extend Rep.StockSponsor_selectBody y
  freshCase C s a n _ h :=
    (h (((s.E_p n).E_plug (Rep.K 0) a).Signed_neg.cons C)).endWith fun g y =>
      (((s.E_all a).Signed_neg.Static_firstSlot C).via id g).StockSponsor_family y
  betaTCase C s a t _ h := (h ((t.E_plug (Rep.K 0) a).Signed_pos.cons C)).endWith fun g y =>
    ((((s.E_abs a).E_ap t).Signed_pos.Static_firstSlot C).via id g).StockSponsor_aliasAt y
  betaFCase C s a t _ h := (h ((t.E_plug (Rep.K 0) a).Signed_neg.cons C)).endWith fun g y =>
    ((((s.E_abs a).E_ap t).Signed_neg.Static_firstSlot C).via id g).StockSponsor_aliasAt y

def Rep.Static_fromTree {p : X → Tree} {c : X → Br} (h : Rep u p) (z : Rep u c) :
    Rep u (fun x => fromTree (p x) (c x)) := TreeRec.applyAt treeRules h z

theorem charge_rewrite {k F x y x' y'} (l : ILine k F x y) (p : x = x') (q : y = y') (a : Arg) :
    chargeLine (rewriteLine l p q) a = chargeLine l a := by cases p; cases q; rfl

theorem literal_eq (k : Nat) (F : Frame) (path : List Nat) (p : Tree)
    (ok : (embed p).check k (rows F) = true) :
    literal (annotateTree k F path (embed p) ok).val = fromTree p (rows F) := by
  induction p generalizing F path <;> revert ok <;> rw [embed] <;> intro ok <;> rw [annotateTree] <;>
    simp only [literal,fromTree,choose_slot,charge_rewrite,line_eq]
  all_goals congr 1 <;> apply_assumption

#print axioms Rep.Static_fromTree
#print axioms literal_eq
end StockSponsor.Static
