import NativeQuietGraph
import NativeHistoricalModeAligned

/-! Exact quiet-state graph for the historical numerical marker.
Unlike the well-typed reader interface, this graph also admits stuck
terms as leaves. It needs accessibility of selected reductions only,
and makes no progress assumption. -/
namespace NativeLongAsk.HistoricalQuietGraph
open NativeLongAsk.QuietGraph NativeLazyReceipt NativeLazyReceipt.Semantic
open NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.ModeProof
open Aperture.Code Aperture.Bridge
noncomputable section

def NoSilent (t : Term) : Prop := ¬ ∃ u, Selected t none u
abbrev State := {t : Term // Acc StepRel t ∧ NoSilent t}

theorem normalize (t : Term) (a : Acc StepRel t) : ∃ q : State, Silent t q.val := by
  induction a with
  | intro t h ih =>
    by_cases e : ∃ u, Selected t none u
    · obtain ⟨u,hu⟩ := e
      obtain ⟨q,hq⟩ := ih u ⟨none,hu⟩
      exact ⟨q,.step hu hq⟩
    · exact ⟨⟨t,Acc.intro t h,e⟩,.refl t⟩

theorem silentUnique {t u v : Term} (h : Silent t u) (k : Silent t v)
    (hu : NoSilent u) (hv : NoSilent v) : u=v := by
  induction h generalizing v with
  | refl =>
    cases k with
    | refl => rfl
    | step a b => exact False.elim (hu ⟨_,a⟩)
  | step a b ih =>
    cases k with
    | refl => exact False.elim (hv ⟨_,a⟩)
    | step c d =>
      cases selectedDet a c
      exact ih d hu hv

theorem macroUnique {n : Nat} {t u v : Term} (h : MacroAt n t u)
    (k : MacroAt n t v) (hu : NoSilent u) (hv : NoSilent v) : u=v := by
  obtain ⟨a,ha,hs⟩ := h
  obtain ⟨b,hb,ht⟩ := k
  cases selectedDet ha hb
  exact silentUnique hs ht hu hv

def active (q : State) : Bool :=
  unary NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.activePR
    (NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tCode q.val) == 1

theorem activeIff (q : State) (n : Nat) :
    active q = true ↔ ∃ u, Selected q.val (some n) u := by
  unfold active
  rw [beq_iff_eq]
  exact historicalActiveIff q.val n

theorem quietNumeric (q : State) :
    unary NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.quietPR
      (NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tCode q.val)=1 :=
  (historicalQuietIff q.val).2 q.property.2

theorem macroExists (q : State) (n : Nat) (a : active q = true) :
    ∃ p : State, MacroAt n q.val p.val := by
  obtain ⟨u,hu⟩ := (activeIff q n).1 a
  obtain ⟨p,hp⟩ := normalize u (q.property.1.inv ⟨some n,hu⟩)
  exact ⟨p,u,hu,hp⟩

def queryAt (q : State) (n : Nat) : State :=
  if h : active q = true then Classical.choose (macroExists q n h) else q

theorem queryAtMacro (q : State) (n : Nat) (a : active q = true) :
    MacroAt n q.val (queryAt q n).val := by
  unfold queryAt
  rw [dite_eq_left a]
  exact Classical.choose_spec (macroExists q n a)

theorem queryAtUnique (q p : State) (n : Nat) (a : active q = true)
    (h : MacroAt n q.val p.val) : queryAt q n=p :=
  Subtype.ext (macroUnique (queryAtMacro q n a) h (queryAt q n).property.2 p.property.2)

def toAcc (q : State) : AccTerm := ⟨q.val,q.property.1⟩
def edge (p q : State) : Prop := ∃ n, MacroAt n q.val p.val

theorem edgeWF : WellFounded edge := by
  apply Subrelation.wf _ (InvImage.wf toAcc accStepWF.transGen)
  intro p q h
  obtain ⟨n,u,hs,ht⟩ := h
  exact transSilentAcc ht (q.property.1.inv ⟨some n,hs⟩) (toAcc q)
    (.single ⟨some n,hs⟩) p.property.1

def source : SourceGraph State where
  edge := edge
  wf := edgeWF
  active := active
  next := fun q i => queryAt q (diagPair i).1
  step := by
    intro q h i
    exact ⟨_,queryAtMacro q (diagPair i).1 h⟩
  fair := by
    intro q p h start
    obtain ⟨n,hm⟩ := h
    obtain ⟨u,hu,hs⟩ := hm
    have a : active q = true := (activeIff q n).2 ⟨u,hu⟩
    obtain ⟨i,hi⟩ := diagPair_surj n start
    have hsum := diagPair_sum i
    rw [hi] at hsum
    refine ⟨i,by simp at hsum;omega,?_⟩
    rw [hi]
    exact queryAtUnique q p n a ⟨u,hu,hs⟩
  stop := by
    intro q h p e
    obtain ⟨n,u,hu,ht⟩ := e
    have a : active q = true := (activeIff q n).2 ⟨u,hu⟩
    rw [h] at a
    contradiction

#print axioms normalize
#print axioms activeIff
#print axioms quietNumeric
#print axioms queryAtUnique
#print axioms edgeWF
#print axioms source
end
end NativeLongAsk.HistoricalQuietGraph
