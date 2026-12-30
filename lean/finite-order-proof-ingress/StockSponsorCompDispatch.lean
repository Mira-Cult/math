import StockSponsorCompCov
/-!
**Search terms** · exact historical dispatch | ordered exterior lists |
two arithmetic guard requests | four set-sort outputs

Read back the literal trees selected by the existing Comp renderer.
The proof uses its historical schedule, including the two different
lengths of the exterior list. No alternate solver is substituted for it.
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

open StockCompSourceEntrance (Original original)
open StockCompGoodRosters (Lo Hi)
open StockCompGroundPlug (shell packRoof)
open StockSealedRelationTermSelf (relBody)

open StockCompGoodRosters (x y)
open StockCompNatDirections (observed)


namespace Comprehension
open StockCompCanonicalDirect (kit prepareRequest render)

theorem project {s : Sealed R path} {t : SortTy} {a : Fm} (rule : s.request.rule = .comp t a)
    (e : kit s.request = some ⟨s.request,embed (Provider.comp s.request t a)⟩) :
    Presents s (Provider.comp s.request t a) := by
  intro y hy
  have out : produce s = kit s.request := by
    unfold produce kit
    rw [rule,StockRetainedTheory.compExact]
  exact Option.some.inj (hy.symm.trans (out.trans e))

open StockCompSetPrepared (need localPrep)
open StockTermBucketsTotal (Inputs batch)
open StockCompSetHistorical (extC extG extEq covers)

theorem higher_dispatch {s : Sealed R path} {t : SortTy} {a : Fm}
    (rule : s.request.rule = .comp (.set t) a) :
    Presents s (Provider.comp s.request (.set t) a) := by
  apply project rule
  let r := s.request
  have h := original s (.set t) a rule
  have hk : 1 < r.context.length := by
    have e := h.level
    change t.level+2 < r.context.length at e
    omega
  obtain ⟨p,rs,L,P,W,E⟩ := localPrep s h false
  obtain ⟨q,ss,M,Q,V,F⟩ := localPrep s h true
  have inputs : Inputs r.context.length
      [extG r t a false,extC r t a false p,extG r t a true,extC r t a true q]
      [[need r t a false],rs,[need r t a true],ss] :=
    covers h false (.next (Nat.le_refl _) W P E
      (covers h true (.next (Nat.le_refl _) V Q F .nil)))
  obtain ⟨ys,done,out⟩ := batch hk inputs
  have pick := History.batch done
  change ys = [duty r (.set t) a false,Relate.render (Relate.solve false) p,
    duty r (.set t) a true,Relate.render (Relate.solve false) q] at pick
  rw [set_eq (s:=s) (t:=t) (a:=a) (v:=false) L,set_eq (s:=s) (t:=t) (a:=a) (v:=true) M] at pick
  rw [pick] at out done
  cases out with | next g0 out =>
  cases out with | next p0 out =>
  cases out with | next g1 out =>
  cases out with | next p1 _ =>
  have B := StockCompSetPlan.prepareEq h rule L M
  have exactRun := StockCompSetRender.renderEq h (by rw [extEq]; exact done) g0 p0 g1 p1
  unfold kit
  rw [B]
  change (render (StockCompSetPlan.blueprint r t a p q)).bind _ = _
  rw [exactRun]
  rfl

theorem nat_duty (r : Request) (a : Fm) (v : Bool) :
    History.out (StockCompTwoNatBatch.ext r.context.length (StockCompNatNeed.need r a v)) =
      duty r .nat a v := by
  change Relate.solve false .nat (Relate.demand (StockCompNatNeed.need r a v)) = _
  unfold duty
  apply congrArg (Relate.solve false SortTy.nat)
  cases v <;> rfl

theorem nat_comp (r : Request) (a : Fm) :
    Provider.comp r .nat a = StockCompNatRender.output r a
      (duty r .nat a false) (nat r a false) (duty r .nat a true) (nat r a true) := by
  simp only [Provider.comp,cov,ite_true,StockCompNatRender.output,StockCompNatRender.covTree,Provider.wrap]

theorem nat_dispatch {s : Sealed R path} {a : Fm} (rule : s.request.rule = .comp .nat a) :
    Presents s (Provider.comp s.request .nat a) := by
  apply project rule
  let r := s.request
  have h := original s .nat a rule
  obtain ⟨p,p0,L⟩ := StockCompNatPlan.localMaterial h false
  obtain ⟨q,p1,Q⟩ := StockCompNatPlan.localMaterial h true
  obtain ⟨g0,G0⟩ := StockCompNatNeed.rank0 h false
  obtain ⟨g1,G1⟩ := StockCompNatNeed.rank0 h true
  let z := StockCompNatRender.output r a g0 p0 g1 p1
  have good := StockCompLiteralJoin.goodCheck h
    (Bool.and_eq_true_iff.mp G0.checked).2 (StockCompNatRender.checkedCov L.2.2)
    (Bool.and_eq_true_iff.mp G1.checked).2 (StockCompNatRender.checkedCov Q.2.2)
  have check : z.audit r.context.length r.target = true := StockCompLiteralJoin.packAudit h good
  have B := StockCompNatPreflight.prepareEq h rule L Q
  have exactRun := StockCompNatRender.renderEq h L Q G0 G1 check
  have pick := History.batch (StockCompTwoNatBatch.complete G0 G1)
  simp only [List.map_nil,List.map_cons,nat_duty,List.cons.injEq] at pick
  obtain ⟨e,f,_⟩ := pick
  rw [nat_eq h L,nat_eq h Q,e,f] at exactRun
  unfold kit
  rw [B,nat_comp]
  simp only [bind,Option.bind,exactRun]
  rfl

end Comprehension

theorem Provider.comp_eq (s : Sealed R path) (t : SortTy) (a : Fm)
    (rule : s.request.rule = .comp t a) : Presents s (Provider.comp s.request t a) := by
  cases t with
  | nat => exact Comprehension.nat_dispatch rule
  | set t => exact Comprehension.higher_dispatch rule

#print axioms Provider.comp_eq
end StockSponsor.Static
