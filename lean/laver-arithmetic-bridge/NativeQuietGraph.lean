import NativeLongAskMacroReceipt
import NativeTerminalTrace
import NativeSemanticCompile

/-! Actual selected source quiet graph and its well-founded macro transitions. -/

namespace NativeLongAsk.QuietGraph
theorem noValueStep {t u : Term} {o : Option Nat} (h : Selected t o u) : ¬Value t :=
  fun v => NativeQuery.NativeTerminalTrace.valueNoStep v h

theorem retarget {t u : Term} {n : Nat} (h : Selected t (some n) u) (m : Nat) :
    ∃ v, Selected t (some m) v := by
  generalize e : some n = o at h
  induction h generalizing n with
  | beta h => contradiction
  | typeBeta k b a => contradiction
  | reply n h => exact ⟨_,.reply m h⟩
  | appL h ih =>
    obtain ⟨v,hv⟩:=ih e
    exact ⟨_,.appL hv⟩
  | appR h v ih =>
    obtain ⟨v',hv⟩:=ih e
    exact ⟨_,.appR h hv⟩
  | spec h ih=>
    obtain ⟨v,hv⟩:=ih e
    exact ⟨_,.spec hv⟩
  | ask h ih=>
    obtain ⟨v,hv⟩:=ih e
    exact ⟨_,.ask hv⟩

theorem selectedDet {t u v : Term} {o : Option Nat}
    (h : Selected t o u) (k : Selected t o v) : u=v :=
  NativeQuery.NativeTerminalTrace.selectedDet h k
#print axioms retarget
#print axioms selectedDet
end NativeLongAsk.QuietGraph


namespace NativeLongAsk.QuietGraph
open NativeLazyReceipt

inductive Reaches : Term → Term → Prop where
  | refl (t) : Reaches t t
  | step {t u v} (o : Option Nat) : Selected t o u → Reaches u v → Reaches t v

def Progress (t : Term) : Prop := Value t ∨ ∃ o u, Selected t o u
def AllProgress (t : Term) : Prop := ∀ u, Reaches t u → Progress u

theorem afterProgress {t u : Term} {o : Option Nat} (h : Selected t o u)
    (p : AllProgress t) : AllProgress u :=
  fun v path=>p v (.step o h path)

def Quiet (t : Term) : Prop :=
  (¬∃ u,Selected t none u) ∧ (Value t ∨ ∀ n,∃ u,Selected t (some n) u)

def StepRel (u t : Term) := ∃ o,Selected t o u
abbrev QuietState := {t : Term // Acc StepRel t ∧ AllProgress t ∧ Quiet t}

/-- A typed term's strong normalization and progress suffice for
normalization through exactly the private selected reductions. -/
theorem existsQuiet (t : Term) (h : Acc StepRel t)
    (P : AllProgress t) : ∃ q:QuietState, Silent t q.val := by
  induction h with
  | intro t h ih =>
    by_cases e:∃ u,Selected t none u
    · obtain ⟨u,hu⟩:=e
      obtain ⟨q,hq⟩:=ih u ⟨none,hu⟩ (afterProgress hu P)
      exact ⟨q,.step hu hq⟩
    · have p : Value t∨∀ n,∃ u,Selected t (some n) u := by
        rcases P t (.refl t) with p|⟨o,u,h⟩
        · exact Or.inl p
        · cases o with
          | none=>exact False.elim (e ⟨u,h⟩)
          | some n=>exact Or.inr (retarget h)
      exact ⟨⟨t,Acc.intro t h,P,e,p⟩,.refl t⟩

def MacroAt (n : Nat) (t v : Term) : Prop :=
  ∃ u, Selected t (some n) u ∧ Silent u v

theorem silentDet {t u v : Term} (h : Silent t u) (k : Silent t v)
    (hu : Quiet u) (hv : Quiet v) : u=v := by
  induction h generalizing v with
  | refl t=>
    cases k with
    | refl=>rfl
    | step a b=>exact False.elim (hu.1 ⟨_,a⟩)
  | step a b ih=>
    cases k with
    | refl=>exact False.elim (hv.1 ⟨_,a⟩)
    | step c d=>
      cases selectedDet a c
      exact ih d hu hv

theorem macroDet {n : Nat} {t u v : Term} (h : MacroAt n t u)
    (k : MacroAt n t v) (hu : Quiet u) (hv : Quiet v) : u=v := by
  obtain ⟨a,ha,hs⟩:=h
  obtain ⟨b,hb,ht⟩:=k
  cases selectedDet ha hb
  exact silentDet hs ht hu hv

theorem macroExists (q : QuietState) (n : Nat) (live : ¬Value q.val) :
    ∃ p:QuietState, MacroAt n q.val p.val := by
  obtain ⟨u,hu⟩:=q.property.2.2.2.resolve_left live n
  obtain ⟨p,hp⟩:=existsQuiet u (q.property.1.inv ⟨some n,hu⟩) (afterProgress hu q.property.2.1)
  exact ⟨p,u,hu,hp⟩

abbrev AccTerm := {t : Term // Acc StepRel t}
def accStep (a b : AccTerm) := StepRel a.val b.val
theorem accStepWF : WellFounded accStep := by
  have aux (t : Term) (h : Acc StepRel t) : Acc accStep ⟨t,h⟩ := by
    induction h with
    | intro t _ ih =>
      constructor
      intro p hp
      exact ih p.val hp
  exact ⟨fun t=>aux t.val t.property⟩

def quietToAcc (q : QuietState) : AccTerm := ⟨q.val,q.property.1⟩

/-- Transport a silent suffix along an existing nonempty reduction path
inside the accessible part of the full source-step relation. -/
theorem transSilentAcc {a b : Term} (h : Silent a b)
    (ha : Acc StepRel a) (z : AccTerm)
    (p : Relation.TransGen accStep ⟨a,ha⟩ z)
    (hb : Acc StepRel b) : Relation.TransGen accStep ⟨b,hb⟩ z := by
  induction h with
  | refl => exact p
  | step hs hr ih =>
    apply ih (ha.inv ⟨none,hs⟩)
    exact (Relation.TransGen.single (r:=accStep) (show accStep ⟨_,ha.inv ⟨none,hs⟩⟩ ⟨_,ha⟩ from ⟨none,hs⟩)).trans p

def quietEdge (p q : QuietState) := ¬Value q.val ∧ ∃ n,MacroAt n q.val p.val
theorem quietEdgeWF : WellFounded quietEdge := by
  apply Subrelation.wf _ (InvImage.wf quietToAcc accStepWF.transGen)
  intro p q h
  obtain ⟨n,u,hs,ht⟩:=h.2
  exact transSilentAcc ht (q.property.1.inv ⟨some n,hs⟩) (quietToAcc q)
    (.single ⟨some n,hs⟩) p.property.1

theorem valueIsValue {t : Term} : Value t ↔ isValue t=true :=
  ⟨fun h=>by cases h <;> rfl,valueOf⟩

def active (q : QuietState) : Bool := !isValue q.val
theorem activeIff (q : QuietState) : active q=true ↔ ¬Value q.val := by
  simp [active,valueIsValue]

noncomputable def queryAt (q : QuietState) (n : Nat) : QuietState :=
  if h : active q=true then Classical.choose (macroExists q n ((activeIff q).1 h)) else q

theorem queryAtMacro (q : QuietState) (n : Nat) (h : active q=true) :
    MacroAt n q.val (queryAt q n).val := by
  unfold queryAt
  rw [dite_eq_left h]
  exact Classical.choose_spec (macroExists q n ((activeIff q).1 h))

theorem queryAtUnique (q p : QuietState) (n : Nat) (h : active q=true)
    (k : MacroAt n q.val p.val) : queryAt q n=p :=
  Subtype.ext (macroDet (queryAtMacro q n h) k (queryAt q n).property.2.2 p.property.2.2)

#print axioms existsQuiet
#print axioms quietEdgeWF
#print axioms queryAtUnique
end NativeLongAsk.QuietGraph


namespace NativeLongAsk.QuietGraph
open NativeLazyReceipt.Semantic
noncomputable section

/-- Actual quiet-to-quiet source graph using the historical numerical
diagonal schedule. Its edges are selected replies followed by actual
silent reduction chains, and not a numerical oracle-defined replacement. -/
def source : SourceGraph QuietState where
  edge := quietEdge
  wf := quietEdgeWF
  active := active
  next := fun q i=>queryAt q (diagPair i).1
  step := by
    intro q h i
    exact ⟨(activeIff q).1 h,_,queryAtMacro q (diagPair i).1 h⟩
  fair := by
    intro q p h start
    obtain ⟨hn,n,hm⟩:=h
    have a:active q=true := (activeIff q).2 hn
    obtain ⟨i,hi⟩:=diagPair_surj n start
    have hs:=diagPair_sum i
    rw [hi] at hs
    refine ⟨i,by simp at hs;omega,?_⟩
    rw [hi]
    exact queryAtUnique q p n a hm
  stop := by
    intro q h p e
    have a:active q=true := (activeIff q).2 e.1
    rw [h] at a
    contradiction

#print axioms source
end
end NativeLongAsk.QuietGraph
