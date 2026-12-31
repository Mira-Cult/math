import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNodeHigh
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
variable {g : Nat}

def rawInjectedBank (b : Tm g [] [] CN) (w : Term) : Term :=
  (nodeBank (b.weak W) (Tm.var 0 rfl (WG _ _))).term.plug w
def rawInjectedVector (b : Tm g [] [] CN) (w : Term) : Term :=
  (nodeInject (b.weak W) (Tm.var 0 rfl (WG _ _))).term.plug w

theorem rawInjectedBankValue (b : Tm g [] [] CN) (w : Term) : Value (rawInjectedBank b w) := .lam _ _
theorem rawInjectedVectorValue (b : Tm g [] [] CN) (w : Term) : Value (rawInjectedVector b w) := .gen _ _

theorem rawInjectedVectorEq (b : Tm g [] [] CN) (w : Term) : rawInjectedVector b w =
    rawRecord [.arr CN W,L] [rawInjectedBank b w,(lZero (g:=g) (Δ:=[]) (Γ:=[W])).term.plug w] := by
  unfold rawInjectedVector nodeInject
  rw [plPairTerm]
  unfold Term.plug rawInjectedBank
  rw [rawRecordSub]
  rfl

theorem rawInjectedBankSilent (b : Tm g [] [] CN) (w k : Term) (n : Nat) (hb : NumRep n b.term) (hk : NumRep n k) :
    Silent (.app (rawInjectedBank b w) k) w := by
  obtain ⟨v,e,hv⟩:=hk
  apply silentTrans (silentAppR e (rawInjectedBankValue b w))
  unfold rawInjectedBank
  rw [nodeBankTerm]
  unfold Term.plug
  simp only [Term.sub,rawChooseSub,rawEqZeroSub,Tm.weak,Tm.rename,Tm.var,termSubLift]
  simp only [termSubRen,termSubId,Term.upSub]
  refine silentTrans (silentBeta _ _ hv.1) ?_
  unfold Term.plug
  rw [rawChooseSub,rawEqZeroSub]
  simp only [Term.sub,termSubRen,termSubId]
  have r := rawEqZeroRep b.term v hb ⟨v,.refl _,hv⟩
  simp only [ite_true] at r
  exact by simpa only [ite_true] using rawChooseLazyRun W (rawEqZero b.term v) w _ r

theorem rawInjectedBankProjection (b : Tm g [] [] CN) (w : Term) :
    Silent (Abstract.rawBank (rawInjectedVector b w)) (rawInjectedBank b w) := by
  rw [rawInjectedVectorEq]
  exact rawProjectEval [.arr CN W,L] (.arr CN W) 1 _ _ rfl (by simp)
    (.cons (.refl _) (rawInjectedBankValue b w) (.cons (.refl _) (.gen _ _) .nil))

theorem rawNodeCallbackSilent (b : Tm g [] [] CN) (h : Tm g [] [] (.arr PL L)) (w : Term) (hv : Value w) :
    Silent (.app (nodeCallback b h).term w) (.app h.term (rawInjectedVector b w)) := by
  refine silentTrans (silentBeta W _ hv) ?_
  change Silent ((Term.app (h.term.ren (·+1)) (nodeInject (b.weak W) (Tm.var 0 rfl (WG _ _))).term).plug w) _
  unfold Term.plug rawInjectedVector
  simp only [Term.sub,termSubRen,termSubId]
  exact .refl _

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

theorem rawSinjectLocalRep {b : I} (o : sys.Occ) (h : lt b (sys.tag o)) (k : ClosedTm g CN) (w : Term)
    (t : ClassTree wf b) (hk : NumRep (sys.label b) k.term) (hw : SGlobal wf sys b t w) :
    SLocal wf sys b o t (rawInjectedVector k w) := by
  rw [sglobalEq wf sys] at hw
  obtain ⟨v,e,hv,hr⟩:=hw
  have ne : sys.tag o≠b := by intro e; subst b; exact wf.irrefl.irrefl _ h
  rw [slocalEq wf sys]
  refine ⟨_,.refl _,rawInjectedVectorValue k w,?_⟩
  simp only [ne,ite_false,h,dite_true]
  intro j hj
  let c := sys.child o b h j hj
  have rep := hr c (sys.childContains o b h j hj)
  have e₁ := silentAppL (rawInjectedBankProjection k w) j
  have e₂ := rawInjectedBankSilent k w j (sys.label b) hk hj
  exact slocalPrefix wf sys b c t (rawWApplyPrefix (silentTrans e₁ (silentTrans e₂ e))) rep

/-- The actual selected local high constructor, for all represented
higher inputs, including noncanonical and initially unevaluated W terms. -/
theorem selectedNodeHighRep {a b : I} (hba : lt b a) (o : sys.Occ) (hbo : lt b (sys.tag o))
    {k : ClosedTm g CN} {h : ClosedTm g (.arr PL L)} {t : ClassTree wf b→ClassTree wf a}
    (hk : NumRep (sys.label b) k.term)
    (hh : ∀ u p,SLocal wf sys b o u p→STree wf sys a (t u) (.app h.term p)) :
    STree wf sys a (ClassTree.high wf hba t) (nodeHigh k h).term := by
  rw [nodeHighTerm,rawLHighTerm]
  apply srepHigh wf sys hba t k.term (nodeCallback k h).term hk
  intro u w hw
  obtain ⟨v,e,hv,hr⟩ := (sglobalEq wf sys b u w).mp hw
  apply streePrefix wf sys a (t u) (silentAppR e (f:=(nodeCallback k h).term) (.lam _ _))
  apply streePrefix wf sys a (t u) (rawNodeCallbackSilent k h v hv)
  exact hh u _ (rawSinjectLocalRep wf sys o hbo k v u hk ((sglobalEq wf sys b u v).mpr ⟨v,.refl _,hv,hr⟩))

#print axioms rawSinjectLocalRep
#print axioms selectedNodeHighRep
end Abstract
end NativeLongAsk.IterativeCollapseTerms
