import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroIndScope
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

open View (quant hWk vWk vArrow)
variable {c f e A : M}

/-! A fixed reserve of nine covers every sharing binder in the
induction template. The number of iterator calls is not used. -/

theorem succSup (x y : M) : S (supN x y) = supN (S x) (S y) := by
  rcases leOrLt x y with h|h
  · rw [View.supRight h,View.supRight (leSucc h)]
  · have e := leTrans (leStep _) h
    rw [View.supLeft e,View.supLeft (leSucc e)]

abbrev Nine (x d : M) := S (S (S (S (S (S (S (S (S x)))))))) ≤ₚ d

theorem nineBase (h : Nine a d) : Nine Z d :=
  leTrans (leSucc (leSucc (leSucc (leSucc (leSucc (leSucc (leSucc (leSucc (leSucc (leZ a)))))))))) h

macro "indBudget" : tactic =>
  `(tactic| (
    simp only [succSup,supLe]
    all_goals repeat' apply And.intro
    iterate 9 all_goals first | assumption | apply leTrans (leStep _)
    all_goals assumption))

def stepPacket (i a b f : M) :=
  makePack (numeral (sn i)) b (risePack i (digitPort O (numeral i)))
    (doStep (lit 5) (wk i) (wk a) (under f))

theorem stepPacketT (ok : Clean g) (u : Good a) (l : Good b)
    (ka : Nine (height a) d) (kb : Nine (height b) d)
    (s : StepAt D g (lit 4) i a b f) (x : At O g (numeral i)) (y : At Z g a) :
    Proves nativeB v d D g (stepPacket i a b f)
      (packetN (riseN (varN O)) (feedN (feedN (varN (lit 5)) (varN (lit 2))) (varN O)))
      (pkg (numeral (sn i)) b) := by
  have lo := nineBase ka
  have k : height (pkg (numeral (sn i)) b) <ₚ d := by
    rw [hPkg (vNumeral _) l.validity,hNumeral]
    change S (S (S (S (supN (lit 3) (S (height b)))))) ≤ₚ d
    indBudget
  have l4 : lit 4 ≤ₚ d := smallArg (k:=9) (by decide) lo
  refine pkgMakeT ok (goodNumber s.2.1.snOf.normal) l k
    (riseT ok l4 s.2.1 (portT x)) ?_
  refine (s.next _).use u.weaker l.weaker ?_ (slotNext y _)
  rw [← wkNumeral]
  exact slotNext x _

def stepBody (i a b f : M) :=
  lamAt (numeral i) (lamAt (wk a)
    (stepPacket (wk (wk i)) (wk (wk a)) (wk (wk b)) (under (under f))))
def bodyCode : M :=
  bindN (bindN (packetN (riseN (varN O)) (feedN (feedN (varN (lit 5)) (varN (lit 2))) (varN O))))

theorem stepBodyT (ok : Clean g) (u : Good a) (l : Good b)
    (ka : Nine (height a) d) (kb : Nine (height b) d)
    (s : StepAt D g (lit 2) i a b f) :
    Proves nativeB v d D g (stepBody i a b f) bodyCode
      (arr (numeral i) (arr a (pkg (numeral (sn i)) b))) := by
  have lo := nineBase ka
  have n := goodNumber s.2.1.normal
  have z := goodNumber s.2.1.snOf.normal
  have r := goodPkg z l
  have m := u.arr r
  have k : height (arr (numeral i) (arr a (pkg (numeral (sn i)) b))) ≤ₚ d := by
    rw [hArr n.validity m.validity,hArr u.validity r.validity,hPkg z.validity l.validity,
      hNumeral,hNumeral]
    indBudget
  have t := k
  rw [hArr n.validity m.validity] at t
  have bnd : height (arr (wk a) (wk (pkg (numeral (sn i)) b))) ≤ₚ d := by
    rw [← wkArr,hWk m.validity];exact leTrans (leStep _) (supLt.mp t).2
  have ok' := ok.next n.weaker
  have ok'' := ok'.next u.weaker.weaker
  refine Proves.lam ?_ ok.1 n.validity m.validity k
  rw [wkArr]
  refine Proves.lam ?_ ok'.1 u.weaker.validity r.weaker.validity bnd
  rw [wkPkg z.2 l.2,wkPkg z.weaker.2 l.weaker.2,
    wkNumeral (sn i),wkNumeral (wk (sn i)),wkSn,wkSn]
  refine stepPacketT ok'' u.weaker.weaker l.weaker.weaker ?_ ?_
    ((s.next _).next _) ?_ (slotHere ..)
  · rw [hWk u.weaker.validity,hWk u.validity];exact ka
  · rw [hWk l.weaker.validity,hWk l.validity];exact kb
  · rw [← wkNumeral,← wkNumeral]
    exact slotNext (slotHere _ _) _

def stepProg (v a : M) :=
  let i := variableN (Z : M)
  let t := pkg (numeral (sn i)) (nextOpen a)
  introA (chunk a) (appAt (openPack v (numeral i) a t (digitPort Z (chunk a)))
    (stepBody i a (nextOpen a) (under (arr a (nextOpen a)))))

def stepCode (v : M) := bindN (feedN (sealN (varN Z) (prodWireN v)) bodyCode)

theorem stepProgT (ok : Clean g) (u : Good a) (ka : Nine (height a) d)
    (h : At O g (hyp a)) :
    Proves nativeB v d D g (stepProg v a) (stepCode v)
      (arrow (chunk a) (nextOpen (chunk a))) := by
  have lo := nineBase ka
  have k : height (arrow (chunk a) (nextOpen (chunk a))) ≤ₚ d := by
    rw [heightArrow,hNext u.chunk.validity,supEq,hChunk u.validity]
    indBudget
  have s := StepAt.start (D:=D) h u (chunk a)
  have acc := goodNumber s.2.1.normal
  have z := goodNumber s.2.1.snOf.normal
  have res := goodPkg z u.inc
  have bnd : height (resume (numeral (variableN Z)) a
      (pkg (numeral (sn (variableN Z))) (nextOpen a))) ≤ₚ d := by
    rw [hResume acc.validity u.validity res.validity,hPkg z.validity u.inc.validity,
      hNumeral,hNumeral,hNext u.validity]
    indBudget
  refine Proves.bindA ?_ ok.1 u.chunk.validity u.chunk.inc.validity k
  rw [nextChunk u]
  refine (pkgOpenT acc u res bnd (portT (slotHere _ _))).app
    (stepBodyT (ok.next u.chunk) u u.inc ka ?_ s) (acc.arr (u.arr res)).1 res.1
  rw [hNext u.validity];exact ka

declare_model_quote qZstepPacket for stepPacket [a, b, c, d]

declare_model_quote qZstepBody for stepBody [a, b, c, d]

declare_model_quote qZstepProg for stepProg [a, b]

#print axioms stepBodyT
#print axioms stepProgT
end Aperture.PRA.Finite.Expr.Plain
