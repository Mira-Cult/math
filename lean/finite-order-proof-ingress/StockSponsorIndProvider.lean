import StockSponsorIndInstall
/-!
**Search terms** · original Ind provider | arbitrary finite formula |
retained induction tree compiler | both exact subcalls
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

open StockTheoryLeafEnvelope (Root Sealed construct Reply Kit)
open StockLazyShellLocal (Handle Leaf)
open StockPreparedReady (prepareStart Installed)
open StockRetainedTheory (constructRetained constructExact)
open StockAllTheoryReadyUnified (policy)
variable {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}

open Z3Source (Ctx)
open StockTheoryLeafEnvelope (nominal Binder)
open StockRetainedTheory (produce)
open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
variable {path : List Nat}

open StockNatMatrixCov (NumPlan NatPair)
open StockTheoryNatCovKits (selfLayout)
open StockScopedLinkedNumber (Layout)
open StockNatPairHistorical (leftRoof rightRoof)

open StockNatMatrixCov (Cell selfBasis selfCell Basis)
open Relate (D)

open Matrix

open StockTheoryLeafEnvelope (Request Cursor guardPorts reserveAt)
open StockHigherSetInitialNat (keys)
open StockIndInitialNumbers renaming recipe → cellRecipe
open StockIndOriginalGuardTable (old)
open StockNatMatrixCov (GuardCell)

open StockIndMatrixEnvelope (instBody WBody Cov SiteHole Prepared plugAt finish stepCase)
open StockIndPrepareTotal (blueprint outerRoof invRoof)
open StockPALeavesSymbolicThree (testBody invMatrix stepBody numberZero)
open StockPALeavesSymbolicSix (stepRaw)


open Z3Source (indFormula infer)
open StockIndPrepareRoster (actualWorks)
open StockNatMatrixCov (serveCov serveInd)
open StockIndMatrixEnvelope (sealPlan)

namespace Induction

theorem prepared {r : Request} {φ : Fm} (rule : r.rule = .ind φ) (p : Prepared r) :
    filled p.plan = Provider.ind (Scope.trace r.scope) r.context φ r.target := by
  let ν := nominal r.scope
  let P := form (enter ν .nat) φ
  let S := form (enter ν .nat) φ.substSucc
  let Z := form ν (φ.subst .nat 0 (.num .zero))
  let W := E.abs 0 (WBody P)
  let C := neg (E.induct W)::invRoof r P S Z
  have strong := p.issued
  unfold StockIndMatrixEnvelope.prepare at strong
  rw [rule] at strong
  change (if r.originalSequent ≠ ⟨[],[indFormula φ]⟩ ∨
      infer r.context (.ind φ) ≠ some ⟨[],[indFormula φ]⟩ ∨
      r.target ≠ StockNominalShells.bracket ν r.context ⟨[],[indFormula φ]⟩
    then none else
    if instBody P .zero ≠ Z then none else
    (stepCase ν P S C).bind (fun T =>
      if decide ((blueprint r φ P S Z T).holes.length = 2) &&
        (blueprint r φ P S Z T).holes.all (fun h => h.work.valid r.context.length)
      then some (blueprint r φ P S Z T) else none)) = some p.plan at strong
  split at strong
  · contradiction
  split at strong
  · contradiction
  obtain ⟨t,good,eq⟩ := Option.bind_eq_some_iff.mp strong
  split at eq
  · rw [← Option.some.inj eq,complete,step_eq good]
    unfold Provider.ind whole matrix
    rw [Scope.trace_eq]
    rfl
  · cases eq

theorem output {s : Sealed R path} {φ : Fm} (rule : s.request.rule = .ind φ) {t : Tree}
    (h : serveInd s = some t) :
    t = Provider.ind (Scope.trace s.request.scope) s.request.context φ s.request.target := by
  unfold serveInd at h
  obtain ⟨p,_,rest⟩ := Option.bind_eq_some_iff.mp h
  split at rest
  case _ a b ports =>
    obtain ⟨f,ef,z⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨g,eg,done⟩ := Option.bind_eq_some_iff.mp z
    have actual := actualWorks s p _ rule
    simp only [ports,List.map_cons,List.map_nil,List.cons.injEq] at actual
    have ha : a.work.owner = s.request := by rw [actual.1]; rfl
    have hb : b.work.owner = s.request := by rw [actual.2.1]; rfl
    rw [serve ha ef,serve hb eg] at done
    exact (installed ports done).trans (prepared rule p)
  · contradiction

end Induction

theorem Provider.ind_eq (s : Sealed R path) (φ : Fm) (rule : s.request.rule = .ind φ) :
    Presents s (Provider.ind (Scope.trace s.request.scope) s.request.context φ s.request.target) := by
  intro y ok
  simp only [produce,rule,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨t,done,h⟩ := ok
  cases h
  rw [Induction.output rule done]

#print axioms Provider.ind_eq

end StockSponsor.Static
