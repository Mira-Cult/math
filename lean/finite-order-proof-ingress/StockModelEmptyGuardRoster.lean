import StockModelConstantMap
import StockModelEmptyContext
import StockSponsorIncidencePR
import StockSponsorPRACoding

/-! No inherited guard row exists in an empty source context of arbitrary
model-valued width. These are the actual historical roster PR expressions. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelEmptyGuardRoster
open Bridge Code
open StockSponsor.Static (Calc Rep binary foldStep down)
open StockSponsor.Graph.Numeric (rev cat)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRScaffold (lookupPR dropPR)
open StockModelPackedMap (nil)
open StockModelEmptyContext (reverse flat_loop head_ctx tail_ctx)
open StockOriginalLaunchIngress (emptyCtx empty_zero exact_width)
open StockActualTable (length_zero)
open StockModelStaticList2 (rev_nil range_zero)
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {c : X → Z3Source.Ctx} {s : X → Z3Source.SortTy}
  {l : X → StockSponsor.Static.Scope}

theorem one_m (p q : PR 1) (w : M) :
    at1 (one p q) w = at1 p (at1 q w) := by
  unfold at1
  rw [oneE]
  rfl

theorem two_m (p : PR 2) (q r : PR 1) (w : M) :
    at1 (two p q r) w = at2 p (at1 q w) (at1 r w) := by
  unfold at1 at2
  rw [twoE]
  rfl

theorem src_m (w : M) : at1 (.proj 0) w = w := by
  unfold at1
  rw [Equations.proj]
  rfl

omit [Model M] in
theorem first_m (w : M) : at1 Code.first w = F w := by
  exact fE _

omit [Model M] in
theorem second_m (w : M) : at1 Code.second w = G w := by
  exact gE _

theorem binary_m (p : PR 1) (a b : M) :
    at2 (binary p) a b = at1 p (pairN a b) := by
  unfold at2 binary
  rw [oneE,pairE,Equations.proj,Equations.proj]
  rfl

theorem zero_m (w : M) : at1 (constant 0) w = Z := by
  unfold at1
  rw [constE]
  rfl

theorem drop_raw (i n : M) : at2 dropPR i (emptyCtx n) = emptyCtx (n ⊖ₚ i) := by
  refine Model.induction (fun j => at2 dropPR j (emptyCtx n) = emptyCtx (n ⊖ₚ j)) ?_ ?_ ?_ i
  · unfold emptyCtx
    pra_matrix
  · rw [StockSponsor.PRA.dropPR_Z,subZ]
  · intro j h
    rw [StockSponsor.PRA.dropPR_S,h,StockWordFields.tail_model,tail_ctx,subS]

theorem lookup_raw (i n : M) : P (at2 lookupPR i (emptyCtx n)) = Z := by
  rw [StockSponsor.PRA.lookupPR_eval,drop_raw,StockSponsor.PRA.headPR_eval]
  by_cases h : emptyCtx (n ⊖ₚ i) = Z
  · rw [h,condZ,predZ]
  · have e := StockPairRaw.cons_eta (emptyCtx (n ⊖ₚ i)) h
    have q := StockSponsor.PRA.headPR_cons (head (emptyCtx (n ⊖ₚ i))) (tail (emptyCtx (n ⊖ₚ i)))
    rw [e,head_ctx] at q
    rw [← StockSponsor.PRA.headPR_eval,q,predS]

theorem depth_model (z : Rep u c) (p : Rep u s) (w n : M)
    (h : at1 z.out.pr w = emptyCtx n) : at1 (z.Ctx_depth p).out.pr w = Z := by
  let d := two lookupPR p.level.out.pr z.out.pr
  change at1 (chooseZero d (constant 0) (one pred d)) w = Z
  have dn : P (at1 d w) = Z := by unfold d; rw [two_m,h,lookup_raw]
  by_cases e : at1 d w = Z
  · unfold at1 at e ⊢
    rw [chooseE,e,condZ,constE]
    rfl
  · unfold at1 at e dn ⊢
    rw [chooseE,condNZ e,oneE,predE,dn]

theorem level_exact (d : PR 1) (w : M) (h : at1 d w = Z) :
    at1 (two rev (one down d) (constant 0)) w = Z := by
  rw [two_m,one_m,h,zero_m,range_zero]

theorem flat_model (a : PR 1) (w n : M) (h : at1 a w = emptyCtx n) :
    let ar := two rev a (constant 0)
    at1 (one Code.second
      (two (iterate (foldStep (two cat (one Code.first (.proj 0)) (one Code.second (.proj 0)))))
        (one lenPR ar) (pair ar (constant 0)))) w = Z := by
  intro ar
  let op : PR 1 := two cat (one Code.first (.proj 0)) (one Code.second (.proj 0))
  have opZ : at1 op (pairN (Z : M) Z) = Z := by
    unfold op
    rw [two_m,one_m,one_m,src_m,first_m,second_m,fstPair,sndPair]
    unfold cat
    let v := push (Z : M) (push Z Fin.elim0)
    have v0 : v 0 = Z := rfl
    have v1 : v 1 = Z := rfl
    change eval _ v = _
    rw [twoE,twoE,Equations.proj,v0,Equations.proj,v1,Equations.zero,rev_nil,rev_nil]
  have r : at1 ar w = emptyCtx n := by unfold ar; rw [two_m,h,zero_m,reverse]
  have length : at1 (one lenPR ar) w = n := by rw [one_m,r,exact_width]
  have init : at1 (pair ar (constant 0)) w = pairN (emptyCtx n) Z := by
    unfold at1
    rw [pairE]
    change pairN (at1 ar w) (at1 (constant 0) w) = _
    rw [r,zero_m]
  rw [one_m,second_m,two_m,length,init]
  change G (run (foldStep op) n (pairN (emptyCtx n) Z)) = Z
  rw [flat_loop _ _ _ opZ (leR _),subSelf,empty_zero,sndPair]

theorem empty_header (p : Rep u l) (z : Rep u c) (w n : M)
    (h : at1 z.out.pr w = emptyCtx n) : at1 (p.Scope_header z).out.pr w = Z := by
  let v := z.length.List_range.out.pr
  let a := (Rep.item (A:=Nat) u).SortTy_ofLevel
  let d := (z.param Nat).Ctx_depth a
  let f : PR 1 := (Rep.tabulate (fun x (i : Nat) => (Z3Source.SortTy.ofLevel x.1,i)) d.List_range ((a.param Nat).pair
    (Rep.item (A:=Nat) (fun j : Nat × X =>
      Aperture.Batch.encode (StockSponsor.Static.code j.1) (u j.2))))).out.pr
  let b := two (mapVec (binary f)) v (.proj 0)
  have bf : ∀ i : M, at2 (binary f) i w = Z := by
    intro i
    rw [binary_m]
    have d0 : at1 d.out.pr (pairN i w) = Z := by
      apply depth_model (z.param Nat) a _ n
      change at1 (one z.out.pr (one Code.second (.proj 0))) (pairN i w) = _
      rw [one_m,one_m,src_m,second_m,sndPair,h]
    change at1 (two (mapVec _) (two rev (one down d.out.pr) (constant 0)) (.proj 0))
      (pairN i w) = Z
    rw [two_m,level_exact _ _ d0,nil]
  have bz : at1 b w = emptyCtx (at1 lenPR (at1 v w)) := by
    unfold b
    rw [two_m,src_m,StockModelConstantMap.exact _ _ _ bf]
  have kz : at1 z.Scope_keys.out.pr w = Z := by
    change at1 (one Code.second
      (two (iterate (foldStep (two cat (one Code.first (.proj 0)) (one Code.second (.proj 0)))))
        (one lenPR (two rev b (constant 0))) (pair (two rev b (constant 0)) (constant 0)))) w = Z
    exact flat_model _ _ _ bz
  change at1 (two (mapVec _) z.Scope_keys.out.pr (.proj 0)) w = _
  rw [two_m,kz,nil]

theorem empty_left0 (z : Rep u c) (w n : M)
    (h : at1 z.out.pr w = emptyCtx n) : at1 z.Paths_left0.out.pr w = Z := by
  change at1 (one lenPR (Rep.Scope_header Rep.nil z).out.pr) w = Z
  rw [one_m,empty_header _ _ _ _ h,length_zero]

#print axioms empty_left0
end Aperture.PRA.StockModelEmptyGuardRoster
