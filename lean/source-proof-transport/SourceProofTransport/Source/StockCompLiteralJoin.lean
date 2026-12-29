import SourceProofTransport.Source.StockCompGoodRosters
import SourceProofTransport.Source.StockLocalNumberCheck

/-! Typed pure join for the literal trees actually installed by Comp's
source-only provider. Directions and Spec remain distinct original children. -/
namespace StockCompLiteralJoin
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockTheoryLeafEnvelope (Request)
open StockCompSourceEntrance StockCompGoodRosters StockLocalNumberCheck
open StockPALeavesSymbolicThree (rightF)
open StockTesterGoodGuards (andFChecked)

theorem betaBody {s : SortTy} {z a : E} (hz : ClosedAt 0 z) :
    E.plug z 0 (.conj (g s) a) = .conj (.guard s z) (E.plug z 0 a) := by
  let M := plugAction z hz
  have h : M.act 0 (.slot 0) = z := rfl
  change M.act 0 (.conj (.guard s (.slot 0)) a) = _
  rw [M.conj,mapGuard,h]
  rfl

def arms (r : Request) (s : SortTy) (a : Fm) (rev : Bool) (low high : Tree) : Tree :=
  let body := E.conj (g s) (matrix r s a)
  let X := StockCompGoodRosters.l r s a rev
  let Y := u r s a rev
  let GX := E.guard s X
  let GY := E.guard s Y
  let aX := bodyX r s a rev
  let aY := bodyY r s a rev
  .betaT s.level body X (.andT GX aX (.betaF s.level body Y (.andF GY aY low high)))

theorem armsCheck {r : Request} {s : SortTy} {a : Fm} {v : Bool} {p q : Tree}
    (hp : p.check r.context.length (Lo r s a v) = true)
    (hq : q.check r.context.length (Hi r s a v) = true) :
    (arms r s a v p q).check r.context.length (C r s a v) = true := by
  let X := StockCompGoodRosters.l r s a v
  let Y := u r s a v
  let aX := bodyX r s a v
  let aY := bodyY r s a v
  let GX := E.guard s X
  let GY := E.guard s Y
  let B := E.conj (g s) (matrix r s a)
  let D' := pos GX::pos aX::pos (.conj GX aX)::C r s a v
  have left : E.plug X 0 B = .conj GX aX := betaBody (by cases v <;> trivial)
  have right : E.plug Y 0 B = .conj GY aY := betaBody (by cases v <;> trivial)
  have c0 : (.andF GY aY p q : Tree).check r.context.length (D r s a v) = true :=
    andFChecked (List.Mem.head _) hp hq
  have atY : neg (.ap (w r s a) Y) ∈ D' := by
    cases v <;> exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have atX : pos (.ap (w r s a) X) ∈ C r s a v := by
    cases v <;> exact List.Mem.tail _ (List.Mem.head _)
  have afterY : (.betaF s.level B Y (.andF GY aY p q) : Tree).check r.context.length D' = true := by
    have J : D r s a v = neg (E.plug Y 0 B)::D' := by rw [right]; rfl
    change (decide (neg (.ap (w r s a) Y) ∈ D') &&
      (.andF GY aY p q : Tree).check r.context.length (neg (E.plug Y 0 B)::D')) = true
    rw [← J,decide_eq_true atY,c0]
    rfl
  let tree := Tree.andT GX aX (.betaF s.level B Y (.andF GY aY p q))
  have mid : tree.check r.context.length (pos (.conj GX aX)::C r s a v) = true :=
    andTChecked (List.Mem.head _) afterY
  change (decide (pos (.ap (w r s a) X) ∈ C r s a v) &&
    tree.check r.context.length (pos (E.plug X 0 B)::C r s a v)) = true
  rw [left,decide_eq_true atX,mid]
  rfl

def good (r : Request) (s : SortTy) (a : Fm) (pl ph ql qh : Tree) : Tree :=
  .fresh s.level (.all s.level (b0 r s a)) (bound (goodRoof r s a))
    (.fresh s.level (b1 r s a) (bound (F0 r s a))
      (StockCanonicalSpec.impF (cross r s a) (pair r s a)
        (.andF (fst r s a) (snd r s a)
          (StockCanonicalSpec.impF (mX r s a) (mY r s a) (arms r s a false pl ph))
          (StockCanonicalSpec.impF (mY r s a) (mX r s a) (arms r s a true ql qh)))))

theorem goodCheck {r : Request} {s : SortTy} {a : Fm} (h : Original r s a)
    {pl ph ql qh : Tree}
    (l0 : pl.check r.context.length (Lo r s a false) = true)
    (l1 : ph.check r.context.length (Hi r s a false) = true)
    (r0 : ql.check r.context.length (Lo r s a true) = true)
    (r1 : qh.check r.context.length (Hi r s a true) = true) :
    (good r s a pl ph ql qh).check r.context.length (goodRoof r s a) = true := by
  let I := pair r s a
  let z := cross r s a
  let L := Tree.andF (fst r s a) (snd r s a)
    (StockCanonicalSpec.impF (mX r s a) (mY r s a) (arms r s a false pl ph))
    (StockCanonicalSpec.impF (mY r s a) (mX r s a) (arms r s a true ql qh))
  have p0 : (StockCanonicalSpec.impF (mX r s a) (mY r s a) (arms r s a false pl ph)).check
      r.context.length (neg (fst r s a)::F r s a) = true :=
    StockCanonicalSpec.impF_check (List.Mem.head _) (armsCheck l0 l1)
  have q0 : (StockCanonicalSpec.impF (mY r s a) (mX r s a) (arms r s a true ql qh)).check
      r.context.length (neg (snd r s a)::F r s a) = true :=
    StockCanonicalSpec.impF_check (List.Mem.head _) (armsCheck r0 r1)
  have LC : L.check r.context.length (F r s a) = true := andFChecked (List.Mem.head _) p0 q0
  have tail : (StockCanonicalSpec.impF z I L).check r.context.length (neg (bare r s a)::F0 r s a) = true :=
    StockCanonicalSpec.impF_check (List.Mem.head _) LC
  have next : (Tree.fresh s.level (b1 r s a) (bound (F0 r s a))
    (StockCanonicalSpec.impF z I L)).check r.context.length (F0 r s a) = true := by
    change ((decide (neg (.all s.level (b1 r s a)) ∈ F0 r s a) && decide (bound (F0 r s a) ≤ bound (F0 r s a))) &&
      (StockCanonicalSpec.impF z I L).check r.context.length
        (neg (E.plug (y r s a) 0 (b1 r s a))::F0 r s a)) = true
    rw [openR _ _ _ h,tail]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (List.Mem.head _),decide_eq_true (Nat.le_refl _)⟩,rfl⟩
  change ((decide (neg (.all s.level (.all s.level (b0 r s a))) ∈ goodRoof r s a) &&
      decide (bound (goodRoof r s a) ≤ bound (goodRoof r s a))) &&
      (Tree.fresh s.level (b1 r s a) (bound (F0 r s a)) (StockCanonicalSpec.impF z I L)).check r.context.length
        (F0 r s a)) = true
  rw [next]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (List.Mem.head _),decide_eq_true (Nat.le_refl _)⟩,rfl⟩

def pack (r : Request) (s : SortTy) (a : Fm) (good : Tree) : Tree :=
  let W := E.plug (w r s a) 0 (sh r s a)
  let U := E.all (s.level+1) (.neg (sh r s a))
  .notF U (.allT (s.level+1) (.neg (sh r s a)) (w r s a)
    (.notT W (.andF (gd r s a) (spec r s a) good
      (StockCanonicalSpec.buildCanonicalSpec s.level (g s) (matrix r s a) (roof r s a)))))

theorem packAudit {r : Request} {s : SortTy} {a : Fm} (h : Original r s a) {p : Tree}
    (main : p.check r.context.length (goodRoof r s a) = true) :
    (pack r s a p).audit r.context.length r.target = true := by
  let W := E.plug (w r s a) 0 (sh r s a)
  let U := E.all (s.level+1) (.neg (sh r s a))
  let C := pos U::r.target
  let D := pos (.neg W)::C
  let f := Tree.andF (gd r s a) (spec r s a) p
    (StockCanonicalSpec.buildCanonicalSpec s.level (g s) (matrix r s a) (roof r s a))
  have principal : neg (.neg U) ∈ r.target := by
    obtain ⟨q,_,_,_,e,rr⟩ := selected h
    have gg : r.target[q.index]? = some (neg (.neg U)) := of_decide_eq_true rr
    exact List.mem_iff_getElem?.mpr ⟨q.index,gg⟩
  have pair : neg (.conj (gd r s a) (spec r s a)) ∈ roof r s a := by
    change neg (.conj (gd r s a) (spec r s a)) ∈ neg W::D
    rw [show W = .conj (gd r s a) (spec r s a) from (shaped h).2]
    exact List.Mem.head _
  have joined : f.check r.context.length (roof r s a) = true := andFChecked pair main (cert h)
  have pre : (Tree.notT W f).check r.context.length D = true := by
    change (decide (pos (.neg W) ∈ D) && f.check r.context.length (roof r s a)) = true
    rw [joined,decide_eq_true (show pos (.neg W) ∈ D from List.Mem.head _)]
    rfl
  have ty := (materialOperands h).2.2
  have launch : (Tree.allT (s.level+1) (.neg (sh r s a)) (w r s a) (.notT W f)).check r.context.length C = true :=
    allTChecked (List.Mem.head _) ty pre
  exact Bool.and_eq_true_iff.mpr ⟨h.wellRoof,by
    change (decide (neg (.neg U) ∈ r.target) && _) = true
    rw [decide_eq_true principal]
    exact launch⟩

end StockCompLiteralJoin
