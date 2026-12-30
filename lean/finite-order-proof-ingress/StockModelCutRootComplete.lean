import StockModelCompilerTotal
import StockModelCutRootParent

/-! Legacy numeric root Cut payment without assuming ParentEquation or
earlier compiler success. This is one exact source case, not the global
object-PRA runtime theorem or a proof of successful material generation. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutRootComplete
open Bridge
open StockModelCutSource (cutWord cut_fields)
open StockModelSourceGrammar (Parsed)
open StockModelRootCutBoundary (cfg pivotCode next ParentEquation)
open StockModelCompilerChild (fetched)
open StockSponsorOriginalRawProof (provesPR)
open StockModelRootSponsorImage (seedStore)
variable {M : Type} [Ops M] [Model M]

theorem children (p a L R : M) (shape : p = cutWord a L R) (ok : Parsed .proof p) :
    let c := StockWordFields.nth (cfg p) 0
    F (fetched (pairN L (pairN c Z))) = Z ∧ F (fetched (pairN R (pairN c Z))) = Z := by
  obtain ⟨_,l,r,_,_⟩ := cut_fields a L R (shape ▸ ok)
  intro c
  constructor
  · apply StockModelCompilerTotal.exact
    rw [fstPair]
    exact l
  · apply StockModelCompilerTotal.exact
    rw [fstPair]
    exact r

theorem parent (p a A L R : M) (shape : p = cutWord a L R)
    (admit : at1 provesPR p = O) : ParentEquation p A := by
  have pl := (StockSponsor.PRA.provesPR_iff p).mp admit |>.1
  have lr := children p a L R shape pl
  exact StockModelCutRootParent.parent p a A L R shape pl admit lr.1 lr.2

theorem canonical (p a L R : M) (shape : p = cutWord a L R)
    (admit : at1 provesPR p = O) :
    StockLocalPayment.Window (at1 StockSponsor.Number.chargePR (at1 StockLegacyRootCursor.cmdPR p))
      (at1 StockSponsor.Number.closedPR p)
      (StockModelCutScopedDebit.after (cfg p) (next p (at1 pivotCode a)) (seedStore (cfg p))) := by
  have pl := (StockSponsor.PRA.provesPR_iff p).mp admit |>.1
  exact StockModelRootCutBoundary.canonical p a L R shape pl admit (parent p a _ L R shape admit)

#print axioms children
#print axioms parent
#print axioms canonical
end Aperture.PRA.StockModelCutRootComplete
