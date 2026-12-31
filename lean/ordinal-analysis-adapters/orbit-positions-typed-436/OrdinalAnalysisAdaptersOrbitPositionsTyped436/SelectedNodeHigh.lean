import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedLConstructors
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NodeHighLocalProof
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
variable {g : Nat}

theorem substitutedBankValue (b : Tm g [] [] CN) (w : Tm g [] [] W) : Value (substitutedBank b w).term := .lam _ _
theorem substitutedZeroValue (w : Tm g [] [] W) : Value (plugClosed lZero w).term := .gen _ _
theorem substitutedInjectValue (b : Tm g [] [] CN) (w : Tm g [] [] W) : Value (substitutedInject b w).term := .gen _ _

theorem substitutedBankSilent (b : Tm g [] [] CN) (w : Tm g [] [] W) (k : Term)
    (n : Nat) (hb : NumRep n b.term) (hk : NumRep n k) : Silent (.app (substitutedBank b w).term k) w.term := by
  obtain ⟨v,e,hv⟩:=hk
  apply (silentTrans (silentAppR e (substitutedBankValue b w)))
  change Silent (.app ((nodeBank (b.weak W) (Tm.var 0 rfl (WG _ _))).term.plug w.term) v) w.term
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
  exact by simpa only [ite_true] using rawChooseLazyRun W (rawEqZero b.term v) w.term _ r

theorem substitutedBankProjection (b : Tm g [] [] CN) (w : Tm g [] [] W) :
    Silent (Abstract.rawBank (substitutedInject b w).term) (substitutedBank b w).term := by
  rw [substitutedInjectPair,plPairTerm]
  exact rawProjectEval [.arr CN W,L] (.arr CN W) 1 _ _ rfl (by simp)
    (.cons (.refl _) (substitutedBankValue b w) (.cons (.refl _) (substitutedZeroValue w) .nil))

theorem nodeCallbackSilent (b : Tm g [] [] CN) (h : Tm g [] [] (.arr PL L)) (w : Tm g [] [] W) (hv : Value w.term) :
    Silent ((nodeCallback b h).app w).term (h.app (substitutedInject b w)).term := by
  refine silentTrans (silentBeta W _ hv) ?_
  change Silent ((Term.app (h.term.ren (·+1)) (nodeInject (b.weak W) (Tm.var 0 rfl (WG _ _))).term).plug w.term) _
  unfold Term.plug
  simp only [Term.sub,termSubRen,termSubId]
  exact .refl _

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

theorem slocalEq (b : I) (o : sys.Occ) (t : ClassTree wf b) (p : Term) :
    SLocal wf sys b o t p ↔ ∃ v,Silent p v ∧ Value v ∧ if sys.tag o=b then STree wf sys b t (rawTop v)
      else if h : lt b (sys.tag o) then ∀ k (hk : NumRep (sys.label b) k),let c:=sys.child o b h k hk
        SLocal wf sys b c t (rawWApply (.app (rawBank v) k) (sys.package c))
      else False := by
  unfold SLocal STree
  rw [selectedRepresentationsEq wf sys b]
  change selectedLocalAt wf sys b (SelectedTree wf sys b _) o t p ↔ _
  conv => lhs; unfold selectedLocalAt; rw [WellFounded.fix_eq]
  rfl

theorem slocalPrefix (b : I) (o : sys.Occ) (t : ClassTree wf b) {p q : Term} (e : Silent p q)
    (r : SLocal wf sys b o t q) : SLocal wf sys b o t p := by
  rw [slocalEq wf sys] at r ⊢
  obtain ⟨v,h,hv,hr⟩:=r
  exact ⟨v,silentTrans e h,hv,hr⟩

theorem sglobalPrefix (b : I) (t : ClassTree wf b) {p q : Term} (e : Silent p q)
    (r : SGlobal wf sys b t q) : SGlobal wf sys b t p := by
  rw [sglobalEq wf sys] at r ⊢
  obtain ⟨v,h,hv,hr⟩:=r
  exact ⟨v,silentTrans e h,hv,hr⟩

theorem rawWApplyPrefix {w v m : Term} (h : Silent w v) : Silent (rawWApply w m) (rawWApply v m) :=
  silentAppL (silentSpec (silentSpec h PL) L) m

/-- Selected analogue of the exact one-coordinate bank lemma. Its
local vector is a value; the matching projection and numerical test
really execute before invoking the chosen smaller package. -/
theorem sinjectLocalRep {b : I} (o : sys.Occ) (h : lt b (sys.tag o)) (k : ClosedTm g CN) (w : ClosedTm g W)
    (t : ClassTree wf b) (hk : NumRep (sys.label b) k.term) (hw : SGlobal wf sys b t w.term) :
    SLocal wf sys b o t (substitutedInject k w).term := by
  rw [sglobalEq wf sys] at hw
  obtain ⟨v,e,hv,hr⟩:=hw
  have ne : sys.tag o≠b := by intro e; subst b; exact wf.irrefl.irrefl _ h
  rw [slocalEq wf sys]
  refine ⟨_,.refl _,substitutedInjectValue k w,?_⟩
  simp only [ne,ite_false,h,dite_true]
  intro j hj
  let c := sys.child o b h j hj
  have rep := hr c (sys.childContains o b h j hj)
  have e₁ := silentAppL (substitutedBankProjection k w) j
  have e₂ := substitutedBankSilent k w j (sys.label b) hk hj
  exact slocalPrefix wf sys b c t (rawWApplyPrefix (silentTrans e₁ (silentTrans e₂ e))) rep

#print axioms sinjectLocalRep
end Abstract
end NativeLongAsk.IterativeCollapseTerms
