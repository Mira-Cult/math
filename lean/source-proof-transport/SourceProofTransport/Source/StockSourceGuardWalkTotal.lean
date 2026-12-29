import SourceProofTransport.Source.StockSourceGuardApertureTotal
import SourceProofTransport.Lazy.StockLazyUnifiedPreparationWell
set_option autoImplicit false
namespace StockSourceGuardTotal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyLogicalPlan
open StockLazyUnifiedPreparation
open StockCanonicalArc (Hop)

theorem exactFocus {F : Frame} {h : Hop} (x : Port F h) : FocusOK (bracket F) h := by
  cases x with
  | free f p => simp [FocusOK,f,p]
  | found i m r pin sign row index =>
    have hit := row.hit
    rw [index] at hit
    simp [FocusOK,pin,sign,bracket,hit]

theorem actualWalkOK {k : Nat} {site : Site} {n : Nat} {F D : Frame} {ops : List Hop}
    (walk : Walk k site n F ops D) : WalkOK k (bracket F) ops (bracket D) := by
  induction walk with
  | done => exact .done
  | more step tail ih =>
    apply WalkOK.step (exactFocus step.focus) step.constraint
    simpa only [bracketApp,makeRows_bracket] using ih

theorem actualApertureWell {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    {h : SealedHead R k F u} (Gd : GuardAperture R k F u h) :
    well k (bracket Gd.D) = true :=
  walkWell (actualWalkOK Gd.actual) u.sorted

theorem available {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    {h : SealedHead R k F u} (Gd : GuardAperture R k F u h) (hk : 1 < k) :
    ∃ basis T, h.serveGuard Gd.source K = some (basis,T) ∧
      T.check Gd.source.context.length Gd.source.goal = true :=
  atAperture Gd hk (actualApertureWell Gd)

#print axioms actualApertureWell
#print axioms available
end StockSourceGuardTotal
