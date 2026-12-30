import StockSponsorSourceCompiler
import StockSponsorOriginalImageBase

/-! The canonical original source word supplies both the exact all-rule
ordinal Plan and its ordered initial store. No selected runtime path, side
certificate, source arena, material reply or already-prepared Plan is input. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorOriginalImage
open Aperture.Bridge (PR test)
open Aperture.Code (unary one two)
open StockSponsor.Static
open StockSponsor.Static.Occurrence
open StockSponsorOriginalImageBase (authoredRoot authoredAt rootFields)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (rootHandle canonicalRoot Handle bracketApp bracket_stamp)
open StockIndexedCutTree (Frame bracket)
open Z3Source (infer Seq Fm NumTm Ctx Pf)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root)
open StockIndexedUnifiedPRArithmetic (field fieldRun)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)
open StockIndexedSourcePRInferRoot (wholeInfer inferExact)
open StockIndexedSourcePRInferTheory (wordSeq)
open StockSponsor.Number (unitsPR units_exact initial_good unit_payment Good Declines)

def planRootPR : PR 1 := authoredRoot planPR

def planAtPR : PR 2 := authoredAt planPR

def imagePR : PR 1 := StockSponsorOriginalImageBase.image planPR

private theorem agrees (n : Occurrence) : unary planPR n.key = n.written :=
  StockSponsor.Static.plan_exact n

theorem planRoot_exact (R : Root) (q : Seq) (ok : infer R.context R.original = some q)
    (hk : 1 < R.context.length) :
    unary planRootPR (root R) = (locate hk (rootHandle R q ok hk)).written :=
  StockSponsorOriginalImageBase.plan_exact planPR agrees R q ok hk

theorem planAt_exact {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (h : Handle R k F) :
    test planAtPR (root R) (vec h.source.path) = (locate hk h).written + 1 :=
  StockSponsorOriginalImageBase.at_exact planPR agrees hk h

theorem image_exact (R : Root) (q : Seq) (ok : infer R.context R.original = some q)
    (hk : 1 < R.context.length) :
    unary imagePR (root R) = StockSponsor.Number.image hk (rootHandle R q ok hk) :=
  StockSponsorOriginalImageBase.image_exact planPR agrees R q ok hk

/-- One fixed PR sequence on the original proof word and paid index.
The matching actual sequence below does not inspect or re-run any prefix. -/
def marksPR : PR 2 := two unitsPR (one imagePR (.proj 0)) (.proj 1)

theorem marks_run (w n : Nat) : test marksPR w n = test unitsPR (unary imagePR w) n := by
  unfold test marksPR
  rw [Aperture.Code.runTwo,Aperture.Code.runOne]
  rfl

theorem marks_exact (R : Root) (q : Seq) (ok : infer R.context R.original = some q)
    (hk : 1 < R.context.length) (n : Nat) :
    test marksPR (root R) n = StockSponsor.Number.markWord
      (StockSponsor.unitMark (StockSponsor.launch hk (rootHandle R q ok hk)) n) := by
  rw [marks_run,image_exact R q ok hk,units_exact]

theorem root_good (R : Root) (q : Seq) (ok : infer R.context R.original = some q)
    (hk : 1 < R.context.length) :
    Good (test marksPR (root R) 0) := by
  rw [marks_run,image_exact R q ok hk]
  exact initial_good hk (rootHandle R q ok hk)

theorem root_declines (R : Root) (q : Seq) (ok : infer R.context R.original = some q)
    (hk : 1 < R.context.length)
    (bad : StockArithmeticTerminal.badRoof (bracket (canonicalRoot R q)) = true) (n : Nat) :
    Good (test marksPR (root R) n) ∧
      Declines (test marksPR (root R) (n+1)) (test marksPR (root R) n) := by
  simp only [marks_run,image_exact R q ok hk]
  have pay := unit_payment hk (rootHandle R q ok hk) bad n
  exact ⟨pay.1,pay.2.1⟩

def absurdRoot (k : Nat) (p : Pf) : Root := ⟨Ctx.empty k,p⟩
def absurdSeq : Seq := ⟨[],[.eq .nat (.num .zero) (.num (.succ .zero))]⟩

theorem absurd_bad (k : Nat) (p : Pf) :
    StockArithmeticTerminal.badRoof (bracket (canonicalRoot (absurdRoot k p) absurdSeq)) = true := by
  simp only [canonicalRoot,bracketApp,bracket_stamp,absurdRoot,absurdSeq,
    RichGentzen.guards_empty,List.map_nil,List.nil_append,List.map_cons]
  exact StockArithmeticTerminal.badEq .zero (.succ .zero) (by decide)

theorem absurd_width (k : Nat) (p : Pf) (hk : 1 < k) :
    1 < (absurdRoot k p).context.length := by
  simpa [absurdRoot,Ctx.empty] using hk

theorem contradiction_to_numeric_descent (k : Nat) (p : Pf) (hk : 1 < k)
    (ok : infer (Ctx.empty k) p = some absurdSeq) (n : Nat) :
    Good (test marksPR (root (absurdRoot k p)) n) ∧
      Declines (test marksPR (root (absurdRoot k p)) (n+1))
        (test marksPR (root (absurdRoot k p)) n) :=
  root_declines (absurdRoot k p) absurdSeq ok (absurd_width k p hk) (absurd_bad k p) n

#print axioms planRoot_exact
#print axioms planAt_exact
#print axioms image_exact
#print axioms marks_exact
#print axioms contradiction_to_numeric_descent
end StockSponsorOriginalImage
