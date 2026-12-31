import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DescriptorSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedClassRepresentation
import OrdinalAnalysisAdaptersOrbitPositions436.ExplicitNumericCover
import OrdinalAnalysisAdaptersOrbitPositions436.CollapseCoherent
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open Abstract
open ParameterFreeReaders.Buchholz (code uncode)
universe u

/-- Shape relation of independently computed finite raw codes and the
well-founded class tree. This is a mathematical bridge, not an extra
test inserted into the pure executable term. -/
inductive CountableShape {J : Type u} {D : J→Type u} {I : Index}
    (C : CoherentTags I) : RawTerm→RawTree J D→Prop
  | zero : CountableShape C .zero .zero
  | succ {a t} (ha : rawLegal I a=true) (hc : countable I a=true)
      (hd : domain C a=.successor) (h : CountableShape C (branch C a (.num 0)) t) :
      CountableShape C a (.succ t)
  | num {a f} (ha : rawLegal I a=true) (hc : countable I a=true)
      (hd : domain C a=.numeric) (h : ∀ n,CountableShape C (branch C a (.num n)) (f n)) :
      CountableShape C a (.num f)

def CountablePosition (I : Index) := {a : RawTerm // rawLegal I a=true ∧ countable I a=true}
def countableBefore {I : Index} (a b : CountablePosition I) : Prop := rawBefore I a.val b.val=true

def countableChild {I : Index} (C : CoherentTags I) (e : Encoding I)
    (a : CountablePosition I) (n : Nat) (h : BranchAdmits I (domain C a.val) (.num n)) : CountablePosition I :=
  ⟨branch C a.val (.num n),legalBranch C e _ a.property.1 _ h trivial,countableNumericalBranch C _ a.property.2 n⟩

theorem countableChildBefore {I : Index} (C : CoherentTags I) (e : Encoding I)
    (a : CountablePosition I) (n : Nat) (h : BranchAdmits I (domain C a.val) (.num n)) :
    countableBefore (countableChild C e a n h) a :=
  branchStrict C e _ (rawLegalLabels _ a.property.1) _ h

def succPosition {I : Index} (C : CoherentTags I) (e : Encoding I)
    (a : CountablePosition I) (hd : domain C a.val=.successor) : CountablePosition I :=
  countableChild C e a 0 (by rw [hd];trivial)

noncomputable def numPosition {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (a : CountablePosition I) (hd : domain C a.val=.numeric) (n : Nat) : CountablePosition I :=
  countableChild C e a (normalizedIndex C e S a.val a.property.1 hd n) (by rw [hd];trivial)

theorem succPositionBefore {I : Index} (C : CoherentTags I) (e : Encoding I)
    (a : CountablePosition I) (hd : domain C a.val=.successor) :
    countableBefore (succPosition C e a hd) a :=
  countableChildBefore C e a 0 _

theorem numPositionBefore {I : Index} (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C)
    (a : CountablePosition I) (hd : domain C a.val=.numeric) (n : Nat) :
    countableBefore (numPosition C e S a hd n) a :=
  countableChildBefore C e a _ _

/-- The canonical decorated tree is the independent normalized branch
tree, formed by actual well-founded recursion on the countable raw order. -/
noncomputable def canonicalDecoration {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (wf : WellFounded (@countableBefore I)) :
    CountablePosition I→Decorated :=
  wf.fix (fun a rec=>
    if hz:a.val=.zero then .leaf (code a.val+1) else
    if hs:domain C a.val=.successor then .succ (code a.val+1) (rec (succPosition C e a hs) (succPositionBefore C e a hs))
    else
      let h:=properCountableDomain C e a.val a.property.1 a.property.2 hz
      let hn:=h.resolve_left hs
      .limit (code a.val+1) (fun l=>numericCoverBound C q a.val (uncode (l-1)))
        (fun n=>rec (numPosition C e S a hn n) (numPositionBefore C e S a hn n)))

theorem canonicalDecorationZero {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (wf : WellFounded (@countableBefore I))
    (a : CountablePosition I) (hz : a.val=.zero) :
    canonicalDecoration C e S q wf a=.leaf (code a.val+1) := by
  unfold canonicalDecoration
  rw [WellFounded.fix_eq]
  simp [hz]

theorem canonicalDecorationSucc {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (wf : WellFounded (@countableBefore I))
    (a : CountablePosition I) (hs : domain C a.val=.successor) :
    canonicalDecoration C e S q wf a=
      .succ (code a.val+1) (canonicalDecoration C e S q wf (succPosition C e a hs)) := by
  have hz:a.val≠.zero:=fun hz=>by rw [hz,domain] at hs;cases hs
  unfold canonicalDecoration
  rw [WellFounded.fix_eq]
  simp only [dite_eq_right hz,dite_eq_left hs]

theorem canonicalDecorationNum {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (wf : WellFounded (@countableBefore I))
    (a : CountablePosition I) (hn : domain C a.val=.numeric) :
    canonicalDecoration C e S q wf a=
      .limit (code a.val+1) (fun l=>numericCoverBound C q a.val (uncode (l-1)))
        (fun n=>canonicalDecoration C e S q wf (numPosition C e S a hn n)) := by
  have hz:a.val≠.zero:=fun hz=>by rw [hz,domain] at hn;cases hn
  have hs:domain C a.val≠.successor:=by rw [hn];decide
  unfold canonicalDecoration
  rw [WellFounded.fix_eq]
  simp only [dite_eq_right hz,dite_eq_right hs]

theorem canonicalDecorationTag {I : Index} (C : CoherentTags I) (e : Encoding I)
    (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (wf : WellFounded (@countableBefore I))
    (a : CountablePosition I) : (canonicalDecoration C e S q wf a).tag=code a.val+1 := by
  by_cases hz:a.val=.zero
  · rw [canonicalDecorationZero C e S q wf a hz];rfl
  · rcases properCountableDomain C e a.val a.property.1 a.property.2 hz with hs|hn
    · rw [canonicalDecorationSucc C e S q wf a hs];rfl
    · rw [canonicalDecorationNum C e S q wf a hn];rfl

#print axioms canonicalDecorationTag
end NativeLongAsk.IterativeCollapseTerms
