import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecoratedCoherence
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PrependLookupSemantics
import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.NormalizedIndex
import OrdinalAnalysisAdaptersOrbitPositions436.PrependOneCoherent
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code Aperture.Batch
open NativeQuery.NativeSelectedSemantics

def normalizedPrependCoherent {I : Index} (C : CoherentTags I) (e : Encoding I) :
    CoherentTags (swapIndex (prependIndex I)) := swapCoherent (prependCoherent C e)

def prependCover (q : Nat→Nat→Nat) : Nat→Nat→Nat :=
  fun i j=>q (unshiftedLabel i) (unshiftedLabel j)

theorem shiftedLabelCode {I : Index} (h : I.bottom=1) (a : Nat) :
    shiftedLabel a=swapCode (shiftTag I a) := by simp [shiftedLabel,swapCode,shiftTag,h]
theorem prependBottomCode : prependBottom=swapCode newBottom := by rfl

theorem unshiftedShifted (a : Nat) : unshiftedLabel (shiftedLabel a)=a := by
  unfold unshiftedLabel shiftedLabel
  rw [prependSwapInvolutive]
  by_cases e:a=1
  · simp [e,decoded]
  · simp [e,decoded]

theorem normalizedPrependBottomValid (I : Index) :
    (swapIndex (prependIndex I)).valid prependBottom=true := by
  rw [prependBottomCode]
  change (prependIndex I).valid (swapCode (swapCode newBottom))=true
  rw [swap_code_involutive]
  exact newBottomValid I

theorem normalizedPrependShiftValid {I : Index} (h : I.bottom=1) {a : Nat} (ha : I.valid a=true) :
    (swapIndex (prependIndex I)).valid (shiftedLabel a)=true := by
  rw [shiftedLabelCode h]
  change (prependIndex I).valid (swapCode (swapCode (shiftTag I a)))=true
  rw [swap_code_involutive]
  exact shiftValid ha

theorem normalizedPrependValidCases {I : Index} (C : CoherentTags I) (h : I.bottom=1)
    (n : Nat) (hn : (swapIndex (prependIndex I)).valid n=true) :
    n=prependBottom ∨ ∃ a,I.valid a=true ∧ n=shiftedLabel a := by
  change (prependIndex I).valid (swapCode n)=true at hn
  rcases prependValidCases C (swapCode n) hn with eq|⟨a,ha,eq⟩
  · left;rw [prependBottomCode,←eq,swap_code_involutive]
  · right
    refine ⟨a,ha,?_⟩
    rw [shiftedLabelCode h,←eq,swap_code_involutive]

theorem normalizedPrependOrder {I : Index} (C : CoherentTags I) (e : Encoding I) (h : I.bottom=1)
    {a b : Nat} (ha : I.valid a=true) (hb : I.valid b=true) :
    (swapIndex (prependIndex I)).before (shiftedLabel a) (shiftedLabel b)=I.before a b := by
  rw [shiftedLabelCode h,shiftedLabelCode h]
  change (prependIndex I).before (swapCode (swapCode (shiftTag I a))) (swapCode (swapCode (shiftTag I b)))=_
  rw [swap_code_involutive,swap_code_involutive,shiftBefore C e ha hb]

theorem normalizedPrependBottomBefore {I : Index} (h : I.bottom=1) (a : Nat) :
    (swapIndex (prependIndex I)).before prependBottom (shiftedLabel a)=true := by
  rw [prependBottomCode,shiftedLabelCode h]
  change (prependIndex I).before (swapCode (swapCode newBottom)) (swapCode (swapCode (shiftTag I a)))=true
  rw [swap_code_involutive,swap_code_involutive]
  exact newBottomBefore I a

theorem normalizedPrependBottomKind {I : Index} (C : CoherentTags I) (e : Encoding I) :
    (normalizedPrependCoherent C e).kind prependBottom=.zero := by
  rw [prependBottomCode]
  change shiftCase swapCode (prependKind C (swapCode (swapCode newBottom)))=.zero
  rw [swap_code_involutive,prependKindBottom]
  rfl

theorem normalizedPrependOldBottomKind {I : Index} (C : CoherentTags I) (e : Encoding I) (h : I.bottom=1) :
    (normalizedPrependCoherent C e).kind (shiftedLabel I.bottom)=.succ prependBottom := by
  rw [shiftedLabelCode h,prependBottomCode]
  change shiftCase swapCode (prependKind C (swapCode (swapCode (shiftTag I I.bottom))))=.succ _
  rw [swap_code_involutive,prependKindSourceBottom]
  rfl

theorem normalizedPrependKind {I : Index} (C : CoherentTags I) (e : Encoding I) (h : I.bottom=1)
    {a : Nat} (ha : a≠I.bottom) :
    (normalizedPrependCoherent C e).kind (shiftedLabel a)=shiftCase shiftedLabel (C.kind a) := by
  rw [shiftedLabelCode h]
  change shiftCase swapCode (prependKind C (swapCode (swapCode (shiftTag I a))))=_
  rw [swap_code_involutive,prependKindImage C ha]
  cases C.kind a with
  | zero=>rfl
  | succ b=>simp [shiftCase,shiftedLabelCode h]
  | limit f=>
    simp only [shiftCase]
    congr
    funext n
    exact (shiftedLabelCode h (f n)).symm

theorem prependTreeCoherent {I : Index} (C : CoherentTags I) (e : Encoding I) (h : I.bottom=1)
    (q : Nat→Nat→Nat) {i : Nat} {d : Decorated} (r : DecoratedCoherent C q i d) :
    DecoratedCoherent (normalizedPrependCoherent C e) (prependCover q) (shiftedLabel i) (prependTree d) := by
  induction r with
  | leaf i hi hk=>
    have eq:=C.zeroExact i hi hk
    subst i
    exact .succ _ _ _ (normalizedPrependShiftValid h hi) (normalizedPrependOldBottomKind C e h)
      (.leaf _ (normalizedPrependBottomValid I) (normalizedPrependBottomKind C e))
  | succ i μ d hi hk hd ih=>
    have hn:i≠I.bottom:=fun eq=>by subst i;rw [C.bottomZero] at hk;cases hk
    have hh:=normalizedPrependKind C e h hn
    rw [hk] at hh
    exact .succ _ _ _ (normalizedPrependShiftValid h hi) hh ih
  | limit i f ds hi hk hd ih=>
    have hn:i≠I.bottom:=fun eq=>by subst i;rw [C.bottomZero] at hk;cases hk
    have hh:=normalizedPrependKind C e h hn
    rw [hk] at hh
    have eq : prependCover q (shiftedLabel i)=fun n=>q i (unshiftedLabel n) := by funext n;simp [prependCover,unshiftedShifted]
    change DecoratedCoherent (normalizedPrependCoherent C e) (prependCover q) (shiftedLabel i)
      (.limit (shiftedLabel i) (fun n=>q i (unshiftedLabel n)) (fun n=>prependTree (ds n)))
    rw [←eq]
    exact .limit _ _ _ (normalizedPrependShiftValid h hi) hh ih

theorem prependCoverStrict {I : Index} (C : CoherentTags I) (e : Encoding I) (h : I.bottom=1)
    (q : Nat→Nat→Nat) (hq : HasTagCover C q) :
    HasTagCover (normalizedPrependCoherent C e) (prependCover q) := by
  intro i f hi hk j hj hlt
  rcases normalizedPrependValidCases C h i hi with eq|⟨a,ha,eq⟩
  · subst i;rw [normalizedPrependBottomKind C e] at hk;cases hk
  · subst i
    by_cases ha0:a=I.bottom
    · subst a;rw [normalizedPrependOldBottomKind C e h] at hk;cases hk
    · rw [normalizedPrependKind C e h ha0] at hk
      cases hd:C.kind a with
      | zero=>simp [hd,shiftCase] at hk
      | succ μ=>simp [hd,shiftCase] at hk
      | limit ds=>
        simp only [hd,shiftCase] at hk
        cases hk
        rcases normalizedPrependValidCases C h j hj with eq|⟨b,hb,eq⟩
        · subst j
          exact normalizedPrependBottomBefore h _
        · subst j
          rw [normalizedPrependOrder C e h hb ha] at hlt
          have hq' := hq a ds ha hd b hb hlt
          simp only [prependCover,unshiftedShifted]
          rw [normalizedPrependOrder C e h hb (C.limitValid a ds ha hd _).1]
          exact hq'

#print axioms prependTreeCoherent
#print axioms prependCoverStrict
end NativeLongAsk.IterativeCollapseTerms
