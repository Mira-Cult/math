import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NodeHighRepresentation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
universe u v
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeQuery.NativeSelectedSemantics (NumRep)
variable {g : Nat} {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : Occurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

theorem injectBankConv (b : ClosedTm g CN) (w : ClosedTm g W) :
    PureConv (plBank (substitutedInject b w)).term (substitutedBank b w).term := by
  have e : PureConv (substitutedInject b w).term (plPair (substitutedBank b w) (plugClosed lZero w)).term :=
    (substitutedInjectPair b w).symm ▸ PureConv.refl _
  apply (plBankConv e).trans
  apply Red.pureConv _ (plBank (plPair (substitutedBank b w) (plugClosed lZero w))).pure
  exact projectBeta (.cons (substitutedBank b w) (.cons (plugClosed lZero w) .nil)) (.first _ _) plFieldsG

/-- The one-coordinate bank represents the desired actual local input
at every smaller represented class, despite its top component being zero.
This is the key noncircular first part of the paper's local constructor proof. -/
theorem injectLocalRep {b : I} (o : sys.Occ) (h : lt b (sys.tag o)) (k : ClosedTm g CN) (w : ClosedTm g W)
    (t : ClassTree wf b) (hk : NumRep (sys.label b) k.term) (hw : GlobalRep wf sys b w t) :
    LocalRep wf sys b o (substitutedInject k w) t := by
  have ne : sys.tag o≠b := by
    intro e
    subst b
    exact (wf.irrefl.irrefl _) h
  rw [localEq wf sys]
  simp only [ne,ite_false,h,dite_true]
  intro j hj
  let c := sys.child o b h
  have hc : sys.contains c b := sys.childContains o b h
  have rep := (globalEq wf sys b w t).mp hw c hc
  have eq : PureConv (((plBank (substitutedInject k w)).app j).term) w.term :=
    ((injectBankConv k w).appL j.pure).trans (substitutedBankApply k w j (sys.label b) hk hj)
  exact (localConv wf sys b c (wApplyConv eq (sys.package c) (PLG _ _) (LG _ _)) t).mpr rep

/-- Actual native high constructor preserves the represented abstract
higher branch, testing arbitrary local vectors at its declared domain. -/
theorem nodeHighRep {a b : I} (hba : lt b a) (o : sys.Occ) (hbo : lt b (sys.tag o))
    {k : ClosedTm g CN} {h : ClosedTm g (.arr PL L)} {t : ClassTree wf b→ClassTree wf a}
    (hk : NumRep (sys.label b) k.term)
    (hh : ∀ u p,LocalRep wf sys b o p u→TreeRep wf sys a (h.app p) (t u)) :
    TreeRep wf sys a (nodeHigh k h) (ClassTree.high wf hba t) := by
  apply (treeConv wf sys (x:=nodeHigh k h) (y:=lHigh k (nodeCallback k h)) (nodeHighTerm k h ▸ PureConv.refl _ ) _).mpr
  apply repHigh wf sys hba hk
  intro u w hw
  exact (treeConv wf sys ((nodeCallbackBeta k h w).pureConv ((nodeCallback k h).app w).pure) _).mpr
    (hh u (substitutedInject k w) (injectLocalRep wf sys o hbo k w u hk hw))

#print axioms injectLocalRep
#print axioms nodeHighRep
end NativeLongAsk.IterativeCollapseTerms.Abstract
