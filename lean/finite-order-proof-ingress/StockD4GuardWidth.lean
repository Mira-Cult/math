import StockModelOrderedCat
import StockD4OriginalTerminal
import StockModelCutFirstCall
import StockD4OldRootSigned

/-! Source guard-prefix width depends only on encoded original Ctx, not
the current nominal name definition and not the left/right proof role. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4GuardWidth
open Bridge Code StockSponsor.PRA
open StockSponsor.Static (Rep Scope binary)
open StockSponsor.Static.Occurrence (inputWord)
open StockSponsor.Static.Rules (At mkBotL)
open StockModelOrderedCat (size len_map)
open StockModelEmptyGuardRoster (one_m two_m src_m first_m second_m binary_m)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockSponsor.Graph.Numeric (rev cat)
variable {M : Type} [Ops M] [Model M]

theorem head_len {X : Type} {u : X → Nat} {c : X → Z3Source.Ctx} {l : X → StockSponsor.Static.Scope}
    (p : Rep u l) (z : Rep u c) (w : M) :
    size (at1 (p.Scope_header z).out.pr w) = size (at1 z.Scope_keys.out.pr w) := by
  change size (at1 (two (mapVec _) z.Scope_keys.out.pr (.proj 0)) w) = _
  rw [two_m,src_m,len_map]

theorem map_congr (f g : PR 2) (xs x y : M) (same : ∀ i : M, at2 f i x = at2 g i y) :
    at2 (mapVec f) xs x = at2 (mapVec g) xs y := by
  let p : PR 2 := two (mapVec f) (.proj 0) (one first (.proj 1))
  let q : PR 2 := two (mapVec g) (.proj 0) (one second (.proj 1))
  have l (xs : M) : at2 p xs (pairN x y) = at2 (mapVec f) xs x := by
    let v := push xs (push (pairN x y) Fin.elim0)
    have h0 : v 0 = xs := rfl
    have h1 : v 1 = pairN x y := rfl
    change eval p v = _
    rw [twoE,oneE,Equations.proj,Equations.proj,h0,h1,fE,fstPair]
  have r (xs : M) : at2 q xs (pairN x y) = at2 (mapVec g) xs y := by
    let v := push xs (push (pairN x y) Fin.elim0)
    have h0 : v 0 = xs := rfl
    have h1 : v 1 = pairN x y := rfl
    change eval q v = _
    rw [twoE,oneE,Equations.proj,Equations.proj,h0,h1,gE,sndPair]
  rw [← l,← r]
  apply strong_induction_eq
  intro w prior
  rw [l,r]
  by_cases nz : w = Z
  · rw [nz,StockModelPackedMap.nil,StockModelPackedMap.nil]
  · let a := head w
    let b := tail w
    have s : w = consN a b := (StockPairRaw.cons_eta w nz).symm
    have h : S b ≤ₚ w := by rw [s]; exact consGrows _ _
    have exactb := prior b h
    rw [l,r] at exactb
    rw [s,StockModelPackedMap.cons,StockModelPackedMap.cons,same,exactb]

theorem keys_congr {X Y : Type} {u : X → Nat} {v : Y → Nat}
    {a : X → Z3Source.Ctx} {b : Y → Z3Source.Ctx} (p : Rep u a) (q : Rep v b)
    (x y : M) (same : at1 p.out.pr x = at1 q.out.pr y) :
    at1 p.Scope_keys.out.pr x = at1 q.Scope_keys.out.pr y := by
  let vp := p.length.List_range.out.pr
  let vq := q.length.List_range.out.pr
  let ap := (Rep.item (A:=Nat) u).SortTy_ofLevel
  let aq := (Rep.item (A:=Nat) v).SortTy_ofLevel
  let dp := (p.param Nat).Ctx_depth ap
  let dq := (q.param Nat).Ctx_depth aq
  let fp : PR 1 := (Rep.tabulate (fun z (i : Nat) => (Z3Source.SortTy.ofLevel z.1,i))
    dp.List_range ((ap.param Nat).pair (Rep.item (A:=Nat) (fun j : Nat × X =>
      Aperture.Batch.encode (StockSponsor.Static.code j.1) (u j.2))))).out.pr
  let fq : PR 1 := (Rep.tabulate (fun z (i : Nat) => (Z3Source.SortTy.ofLevel z.1,i))
    dq.List_range ((aq.param Nat).pair (Rep.item (A:=Nat) (fun j : Nat × Y =>
      Aperture.Batch.encode (StockSponsor.Static.code j.1) (v j.2))))).out.pr
  let bp := two (mapVec (binary fp)) vp (.proj 0)
  let bq := two (mapVec (binary fq)) vq (.proj 0)
  let op : PR 1 := two cat (one first (.proj 0)) (one second (.proj 0))
  let fuse (a : PR 1) : PR 1 :=
    let revd := two rev a (constant 0)
    one second (two (iterate (StockSponsor.Static.foldStep op))
      (one lenPR revd) (pair revd (constant 0)))
  have e1 : at1 vp x = at1 vq y := by
    change at1 (two rev (one StockSponsor.Static.down (one lenPR p.out.pr)) (constant 0)) x =
      at1 (two rev (one StockSponsor.Static.down (one lenPR q.out.pr)) (constant 0)) y
    rw [two_m,two_m,one_m,one_m,one_m,one_m,same,StockModelEmptyGuardRoster.zero_m,StockModelEmptyGuardRoster.zero_m]
  have body (i : M) : at2 (binary fp) i x = at2 (binary fq) i y := by
    rw [binary_m,binary_m]
    have a1 : at1 dp.out.pr (pairN i x) = at1 dq.out.pr (pairN i y) := by
      let xp := pairN i x
      let yq := pairN i y
      let aP : PR 1 := two StockIndexedUnifiedPRScaffold.lookupPR (one first (.proj 0))
        (one p.out.pr (one second (.proj 0)))
      let aQ : PR 1 := two StockIndexedUnifiedPRScaffold.lookupPR (one first (.proj 0))
        (one q.out.pr (one second (.proj 0)))
      have e : at1 aP xp = at1 aQ yq := by
        unfold aP aQ xp yq
        simp only [two_m,one_m,src_m,first_m,second_m,fstPair,sndPair,same]
      change at1 (chooseZero aP (constant 0) (one pred aP)) xp =
        at1 (chooseZero aQ (constant 0) (one pred aQ)) yq
      unfold at1
      rw [chooseE,chooseE,constE,constE,oneE,oneE]
      change cond (at1 aP xp) _ (at1 pred (at1 aP xp)) =
        cond (at1 aQ yq) _ (at1 pred (at1 aQ yq))
      rw [e]
    change at1 (two (mapVec _) (two rev (one StockSponsor.Static.down dp.out.pr) (constant 0)) (.proj 0))
        (pairN i x) =
      at1 (two (mapVec _) (two rev (one StockSponsor.Static.down dq.out.pr) (constant 0)) (.proj 0))
        (pairN i y)
    rw [two_m,two_m,two_m,two_m,one_m,one_m,a1,StockModelEmptyGuardRoster.zero_m,
      StockModelEmptyGuardRoster.zero_m,src_m,src_m]
    apply map_congr
    intro k
    rw [binary_m,binary_m]
    change at1 (pair (one (one first (.proj 0)) (one second (.proj 0))) (one first (.proj 0)))
      (pairN k (pairN i x)) =
      at1 (pair (one (one first (.proj 0)) (one second (.proj 0))) (one first (.proj 0)))
      (pairN k (pairN i y))
    let vx := push (pairN k (pairN i x)) Fin.elim0
    let vy := push (pairN k (pairN i y)) Fin.elim0
    have hx : vx 0 = pairN k (pairN i x) := rfl
    have hy : vy 0 = pairN k (pairN i y) := rfl
    change eval _ vx = eval _ vy
    simp only [pairE,oneE,Equations.proj,hx,hy,fE,gE,fstPair,sndPair]
    simp only [one_m,src_m,first_m,fstPair]
  have ee : at1 bp x = at1 bq y := by
    unfold bp bq
    rw [two_m,two_m,src_m,src_m,e1]
    exact map_congr _ _ _ x y body
  change at1 (fuse bp) x = at1 (fuse bq) y
  have fuse_model (a : PR 1) (w : M) :
      at1 (fuse a) w =
        at1 second (run (StockSponsor.Static.foldStep op) (size (at2 rev (at1 a w) Z))
          (pairN (at2 rev (at1 a w) Z) Z)) := by
    let r := two rev a (constant 0)
    have er : at1 r w = at2 rev (at1 a w) Z := by
      unfold r
      rw [two_m,StockModelEmptyGuardRoster.zero_m]
    have ep : at1 (pair r (constant 0)) w = pairN (at2 rev (at1 a w) Z) Z := by
      unfold at1
      rw [pairE]
      change pairN (at1 r w) (at1 (constant 0) w) = _
      rw [er,StockModelEmptyGuardRoster.zero_m]
      rfl
    change at1 (one second (two (iterate (StockSponsor.Static.foldStep op)) (one lenPR r)
      (pair r (constant 0)))) w = _
    rw [one_m,two_m,one_m,ep,er]
    rfl
  rw [fuse_model,fuse_model,ee]


def idCtx := (At.scenePR (shape:=Z3Source.Pf.id)).first
def botCtx := (At.scenePR (shape:=mkBotL)).first

theorem id_ctx (w : M) : at1 idCtx.out.pr w = at1 inputWord.second.first.out.pr w := by
  change at1 (one first (one StockModelCutFirstCall.sceneRaw (.proj 0))) w =
    at1 inputWord.second.first.out.pr w
  rw [one_m,one_m,src_m,first_m]
  unfold StockModelCutFirstCall.sceneRaw at1
  rw [pairE,fstPair]
  rfl

theorem bot_ctx (w : M) : at1 botCtx.out.pr w = at1 inputWord.second.first.out.pr w := by
  change at1 (one first (one StockModelCutFirstCall.sceneRaw (.proj 0))) w =
    at1 inputWord.second.first.out.pr w
  rw [one_m,one_m,src_m,first_m]
  unfold StockModelCutFirstCall.sceneRaw at1
  rw [pairE,fstPair]
  rfl

theorem id_width (w : M) :
    at1 StockD4OriginalTerminal.idSeat w = size (at1 StockD4OldRootSigned.rootG w) := by
  change at1 (one lenPR (Rep.Scope_header Rep.nil idCtx).out.pr) w = _
  change _ = size (at1 (inputWord.second.second.Scope_header inputWord.second.first).out.pr w)
  rw [one_m]
  change size (at1 (Rep.Scope_header Rep.nil idCtx).out.pr w) = _
  rw [head_len,head_len,keys_congr idCtx inputWord.second.first w w (id_ctx w)]

theorem bot_width (w : M) :
    at1 StockD4OriginalTerminal.botSeat w = size (at1 StockD4OldRootSigned.rootG w) := by
  change at1 (one lenPR (Rep.Scope_header Rep.nil botCtx).out.pr) w = _
  change _ = size (at1 (inputWord.second.second.Scope_header inputWord.second.first).out.pr w)
  rw [one_m]
  change size (at1 (Rep.Scope_header Rep.nil botCtx).out.pr w) = _
  rw [head_len,head_len,keys_congr botCtx inputWord.second.first w w (bot_ctx w)]

#print axioms id_width
#print axioms bot_width
end Aperture.PRA.StockD4GuardWidth
