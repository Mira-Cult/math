import StockSponsorRootImage
/-!
**Search terms** · Zω contradiction to PR descent | numerical source compiler |
exact unit of a real withdrawal | selected step | Stock proof code |
same reader | no successful precomputation premise

Separate the constructive implication from the ambient well-foundedness
argument. Only the last two theorems below use accessibility. In particular
the input to the implication does not include any admission proof for a
Bill, bound on execution, evaluator result or continuation.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Number
open Aperture.Bridge (PR test)
open Aperture.Code (unary one two)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root proof)
open Z3Source (Pf Seq Ctx infer)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (rootHandle Handle canonicalRoot)
open StockIndexedUnifiedBadTotal (source01 contradiction)
open StockIndexedCutTree (Frame bracket)
open StockArithmeticTerminal (badRoof)
open StockIndexedUnifiedDeterministic (iterate)
open StockLazyUnifiedFront (SelectedReached)
open Static (width)
variable {k : Nat} {R : Root} {F : Frame}

/-- Compose a PR launch function with a two-input PR run. -/
def fromSource (init : PR 1) (run : PR 2) : PR 2 :=
  two run (one init (.proj 0)) (.proj 1)

theorem fromSource_run (init : PR 1) (run : PR 2) (w n : Nat) :
    test (fromSource init run) w n = test run (unary init w) n := by
  unfold test fromSource
  rw [Aperture.Code.runTwo,Aperture.Code.runOne]
  rfl

def rootUnitsPR : PR 2 := fromSource rootImagePR unitsPR

/-- Bare original proof number and time. -/
def FomegaPR : PR 2 := fromSource imagePR unitsPR

theorem root_units (r : Root) (hk : 1 < r.context.length) (q : Seq)
    (ok : infer r.context r.original = some q) (n : Nat) :
    test rootUnitsPR (root r) n =
      markWord (unitMark (launch hk (rootHandle r q ok hk)) n) := by
  rw [rootUnitsPR,fromSource_run,rootImage_exact r hk q ok,units_exact]

theorem FomegaPR_exact (p : Pf) (q : Seq) (ok : uniformCheck p = some q) (n : Nat) :
    test FomegaPR (proof p) n =
      markWord (unitMark
        (launch (width p) (rootHandle (source01 (Z3Source.Support.level p) p) q ok (width p))) n) := by
  rw [FomegaPR,fromSource_run,image_exact p q ok,units_exact]

theorem initial (p : Pf) (q : Seq) (ok : uniformCheck p = some q) :
    Good (test FomegaPR (proof p) 0) := by
  rw [FomegaPR,fromSource_run,image_exact p q ok]
  exact initial_good _ _

/-- Logical content of the unit theorem, with both words and the exact
machine interval recorded. In particular this distinguishes an actual
withdrawal inside a single step from a numerical interpolation. -/
def Delivery (hk : 1 < k) (u : Handle R k F) (bad : badRoof (bracket F) = true)
    (v : Nat → Nat) (n : Nat) : Prop :=
  let s := start u bad
  let a := unitMark (launch hk u)
  v n = markWord (a n) ∧ v (n+1) = markWord (a (n+1)) ∧
  Good (v n) ∧ Declines (v (n+1)) (v n) ∧
  ∃ i j l, Slice hk s n (a n).bill (a (n+1)).bill i j l ∧
    SelectedReached hk (iterate hk s i).cmd (iterate hk s i).badHere ∧
    ∃ (x : Erase.Landing hk u (iterate hk s i)) (y : Erase.Landing hk u (iterate hk s (i+1))),
      x.paid + j = n ∧ Erase.Window x y (j+1+l)

theorem delivered (init : PR 1) (w : Nat) (hk : 1 < k) (u : Handle R k F)
    (eq : unary init w = image hk u) (bad : badRoof (bracket F) = true) (n : Nat) :
    Delivery hk u bad (test (fromSource init unitsPR) w) n := by
  have t : test (fromSource init unitsPR) w = test unitsPR (image hk u) := by
    funext i
    rw [fromSource_run,eq]
  rw [t]
  exact ⟨units_exact hk u n,units_exact hk u (n+1),unit_payment hk u bad n⟩

theorem root_delivery (r : Root) (hk : 1 < r.context.length) (q : Seq)
    (ok : infer r.context r.original = some q) (bad : badRoof (RichGentzen.translate r.context q) = true)
    (n : Nat) :
    Delivery hk (rootHandle r q ok hk) ((roof_eq r q).symm ▸ bad) (test rootUnitsPR (root r)) n :=
  delivered rootImagePR _ hk _ (rootImage_exact r hk q ok) _ n

theorem FomegaPR_delivery (p : Pf)
    (accepted : ∃ k, infer (Ctx.empty k) p = some contradiction) (n : Nat) :
    let r := source01 (Z3Source.Support.level p) p
    let checked := (Z3Source.Support.finiteSupport p contradiction).mpr accepted
    let u := rootHandle r contradiction checked (width p)
    let bad : badRoof (bracket (canonicalRoot r contradiction)) = true :=
      (roof_eq r contradiction).symm ▸ StockReadyAll.exactBadRoof01 (Z3Source.Support.level p)
    Delivery (width p) u bad (test FomegaPR (proof p)) n := by
  intro r checked u bad
  exact delivered imagePR _ (width p) u (image_exact p contradiction checked) bad n

theorem contradiction_descent (p : Pf)
    (accepted : ∃ k, infer (Ctx.empty k) p = some contradiction) (n : Nat) :
    test checkPR (test FomegaPR (proof p) (n+1)) (test FomegaPR (proof p) n) = 1 :=
  (FomegaPR_delivery p accepted n).2.2.2.1

theorem initial_accessible (p : Pf) (q : Seq) (ok : uniformCheck p = some q) :
    Acc Declines (test FomegaPR (proof p) 0) := accessible (initial p q ok)

theorem consistent (p : Pf) : ¬ ∃ k, infer (Ctx.empty k) p = some contradiction := by
  intro accepted
  have acc := initial_accessible p contradiction
    ((Z3Source.Support.finiteSupport p contradiction).mpr accepted)
  have ends : ∀ w, Acc Declines w → ∀ i, w = test FomegaPR (proof p) i → False := by
    intro w a
    induction a with
    | intro w _ ih =>
      intro i eq
      subst w
      exact ih _ (contradiction_descent p accepted i) (i+1) rfl
  exact ends _ acc 0 rfl

#print axioms FomegaPR
#print axioms root_delivery
#print axioms FomegaPR_exact
#print axioms FomegaPR_delivery
#print axioms contradiction_descent
#print axioms initial_accessible
#print axioms consistent

end StockSponsor.Number
