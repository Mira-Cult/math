import SourceProofTransport.Lazy.StockLazyUnifiedFront
import SourceProofTransport.Indexed.StockIndexedCutTreeLift
import SourceProofTransport.Source.StockCanonicalSpec

set_option warningAsError true

namespace StockLazyUnifiedGuardPin
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockIndexedCutTree.Full.Lift (annotateTree localRole)
open StockReadyMath (liftRead)

/-- At the first two uses of the variable guard, don't let the
uncoloured literal's general first-match annotation choose its owner.
The back half remains exactly the same audited material subtree. -/
structure ForallPorts (k : Nat) (F : Frame) (s : Nat) (a : E) (n : Nat)
    (negative positive : Role)
    (stop : Read F negative (neg (.all s a))) (give : Read F positive (pos (.all s a)))
    (raw : CutTree) where
  first : Role
  second : Role
  wit : (E.p s n).kind k [] = some (.obj s)
  room : bound (bracket F) ≤ n
  suffix : Full.ITree k (⟨second,pos (E.plug (.p s n) 0 a)⟩::⟨first,neg (E.plug (.p s n) 0 a)⟩::F)
  exactRaw : (Full.ITree.fresh s a n first stop room
    (.allT s a (.p s n) second (liftRead give ⟨first,neg (E.plug (.p s n) 0 a)⟩) wit suffix)).erase = raw

def ForallPorts.body {k : Nat} {F : Frame} {s : Nat} {a : E} {n : Nat}
    {negative positive : Role} {stop : Read F negative (neg (.all s a))}
    {give : Read F positive (pos (.all s a))} {raw : CutTree}
    (p : ForallPorts k F s a n negative positive stop give raw) : Full.ITree k F :=
  .fresh s a n p.first stop p.room (.allT s a (.p s n) p.second
    (liftRead give ⟨p.first,neg (E.plug (.p s n) 0 a)⟩) p.wit p.suffix)

theorem ForallPorts.body_exact {k : Nat} {F : Frame} {s : Nat} {a : E} {n : Nat}
    {negative positive : Role} {stop : Read F negative (neg (.all s a))}
    {give : Read F positive (pos (.all s a))} {raw : CutTree}
    (p : ForallPorts k F s a n negative positive stop give raw) : p.body.erase = raw := p.exactRaw

def pinForall {k : Nat} {F : Frame} {s : Nat} {a : E} {n : Nat}
    {negative positive : Role} (stop : Read F negative (neg (.all s a)))
    (give : Read F positive (pos (.all s a))) (site : Site) (tail : CutTree)
    (ok : (CutTree.fresh s a n (.allT s a (.p s n) tail)).check k (bracket F) = true) :
    ForallPorts k F s a n negative positive stop give (.fresh s a n (.allT s a (.p s n) tail)) := by
  simp only [CutTree.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  let j := localRole site 0
  let l := localRole (site++[0]) 0
  let B := E.plug (.p s n) 0 a
  let p := annotateTree k (⟨l,pos B⟩::⟨j,neg B⟩::F) (site++[0,0]) tail ok.2.2
  exact ⟨j,l,ok.2.1.2,ok.1.2,p.val,by simp [Full.ITree.erase,p.property]⟩


def HasForallHead (s : Nat) (a : E) (n : Nat) : Tree → Prop
  | .fresh r u m (.allT t v w _) =>
      r=s ∧ t=s ∧ u=a ∧ v=a ∧ m=n ∧ w=.p s n
  | _ => False

theorem forallHeadShape {s : Nat} {a : E} {n : Nat} {v : Tree}
    (h : HasForallHead s a n v) :
    ∃ tail, v = Tree.fresh s a n (.allT s a (.p s n) tail) := by
  cases v <;> try exact False.elim h
  case fresh r u m p =>
    cases p <;> try exact False.elim h
    case allT t v w tail =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
      exact ⟨tail,rfl⟩

theorem forallLiteralShape {k : Nat} {s : Nat} {a : E} (wf : OK k [] (.all s a) .fm) (C : Br) :
    ∃ tail : Tree, StockCanonicalSpec.identity (.all s a) C =
      .fresh s a (bound C) (.allT s a (.p s (bound C)) tail) := by
  apply forallHeadShape
  cases wf with
  | all hs sub =>
    have ctx : E.close (fun _ => E.p 0 0) 1 a = a := sub.close_self _ _ (by simp)
    unfold StockCanonicalSpec.identity HasForallHead
    change s=s ∧ s=s ∧ E.close (fun _ => E.p 0 0) 1 a=a ∧
      E.close (fun _ => E.p 0 0) 1 a=a ∧ bound C=bound C ∧ E.p s (bound C)=E.p s (bound C)
    exact ⟨rfl,rfl,ctx,ctx,rfl,rfl⟩

#print axioms pinForall
#print axioms forallLiteralShape
end StockLazyUnifiedGuardPin
