import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NodeHighLocalProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
universe u v
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeQuery.NativeSelectedSemantics (NumRep)
variable {g : Nat}

/-- The exact lexical bank body used by vectorAt, specialized by
actual grade-preserving substitution of its requested numeral. -/
def vectorBankBody (x : Tm g [] [] L) : Tm g [] [CN] W :=
  copyCoordinate (x.weak CN) (Tm.var 0 rfl (cnGraded _ _))
def vectorBank (x : Tm g [] [] L) : Tm g [] [] (.arr CN W) := Tm.lam (cnGraded _ _) (vectorBankBody x)
def bankAt (x : Tm g [] [] L) (k : Tm g [] [] CN) : Tm g [] [] W := plugClosed (vectorBankBody x) k

theorem vectorBankApply (x : Tm g [] [] L) (k : Tm g [] [] CN) :
    Red ((vectorBank x).app k).term (bankAt x k).term := beta _ _ _
theorem vectorTopBeta (x : Tm g [] [] L) : Red (plTop (vectorAt x)).term x.term :=
  projectBeta (.cons (vectorBank x) (.cons x .nil)) (.next (.first _ _)) plFieldsG
theorem vectorBankBeta (x : Tm g [] [] L) : Red (plBank (vectorAt x)).term (vectorBank x).term :=
  projectBeta (.cons (vectorBank x) (.cons x .nil)) (.first _ _) plFieldsG

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : Occurrences I lt g) [DecidableEq I] [DecidableRel lt]

/-- The concrete vector top coordinate is exact at the package's own
root, independent of all copy/transport assumptions. -/
theorem vectorRootIff {b : I} (o : sys.Occ) (h : sys.tag o=b) (x : ClosedTm g L) (t : ClassTree wf b) :
    LocalRep wf sys b o (vectorAt x) t ↔ TreeRep wf sys b x t := by
  rw [localEq wf sys]
  simp only [h,ite_true]
  exact treeConv wf sys ((vectorTopBeta x).pureConv (plTop (vectorAt x)).pure) t

/-- At a larger package root, vector correctness is exactly the
already-selected smaller child test, with the actual substituted bank
term. This is the secondary induction step in the paper and quantifies
all observational numeral representations, not just the canonical code. -/
theorem vectorLowerIff {b : I} (o : sys.Occ) (h : lt b (sys.tag o)) (x : ClosedTm g L) (t : ClassTree wf b) :
    LocalRep wf sys b o (vectorAt x) t ↔ ∀ k : ClosedTm g CN,NumRep (sys.label b) k.term→
      LocalRep wf sys b (sys.child o b h) (wApply (bankAt x k) (sys.package (sys.child o b h)) (PLG _ _) (LG _ _)) t := by
  have ne : sys.tag o≠b := by intro e; subst b; exact wf.irrefl.irrefl _ h
  rw [localEq wf sys]
  simp only [ne,ite_false,h,dite_true]
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro hk
  let c := sys.child o b h
  have e₁ : PureConv (((plBank (vectorAt x)).app k).term) ((vectorBank x).app k).term :=
    ((vectorBankBeta x).pureConv (plBank (vectorAt x)).pure).appL k.pure
  have e₂ := (vectorBankApply x k).pureConv ((vectorBank x).app k).pure
  exact localConv wf sys b c (wApplyConv (e₁.trans e₂) (sys.package c) (PLG _ _) (LG _ _)) t

#print axioms vectorRootIff
#print axioms vectorLowerIff
end Abstract
end NativeLongAsk.IterativeCollapseTerms
