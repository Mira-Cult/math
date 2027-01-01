import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecoratedDialogue
import NativeQuietGraph
import NativeConcreteOrdinal
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeLazyReceipt.Semantic
open NativeQuery.NativeTerminalTrace (valueNoStep silentReplyExclusive)
open QuietGraph
open Ordinal
open scoped Ordinal
noncomputable section

theorem stepExclusive {t u v : Term} {o : Option Nat} (hs : Selected t none u)
    (h : Selected t o v) : u=v := by
  cases o with
  | none => exact selectedDet hs h
  | some n => exact False.elim (silentReplyExclusive hs h)

theorem accSilent {t u : Term} (e : Silent t u) (h : Acc StepRel u) : Acc StepRel t := by
  induction e with
  | refl => exact h
  | step hs ht ih =>
    have a := ih h
    constructor
    intro v hv
    obtain ⟨o,hv⟩:=hv
    cases stepExclusive hs hv
    exact a

theorem progressSilent {t u : Term} (e : Silent t u) (h : AllProgress u) : AllProgress t := by
  induction e with
  | refl => exact h
  | step hs ht ih =>
    have a := ih h
    intro v hv
    cases hv with
    | refl => exact .inr ⟨none,_,hs⟩
    | step o h' rest =>
      cases stepExclusive hs h'
      exact a _ rest

theorem valueQuiet {t : Term} (h : Value t) : Quiet t :=
  ⟨fun ⟨_,e⟩=>valueNoStep h e,.inl h⟩

theorem askQuiet {f : Term} (h : Value f) : Quiet (.ask f) :=
  ⟨fun ⟨_,e⟩=>silentReplyExclusive e (.reply 0 h),.inr (fun n=>⟨_,.reply n h⟩)⟩

theorem askStep {f u : Term} {o : Option Nat} (hf : Value f) (e : Selected (.ask f) o u) :
    ∃ n, o=some n ∧ u=.app f (numeral n) := by
  cases o with
  | none => exact False.elim (silentReplyExclusive e (.reply 0 hf))
  | some n => exact ⟨n,rfl,selectedDet e (.reply n hf)⟩

theorem DDialogue.safe {d : Decorated} {t : Term} (h : DDialogue d t) :
    Acc StepRel t ∧ AllProgress t := by
  have valueSafe {v : Term} (hv : Value v) : Acc StepRel v ∧ AllProgress v := by
    constructor
    · constructor; intro u hu; obtain ⟨o,he⟩:=hu; exact False.elim (valueNoStep hv he)
    · intro u hu; cases hu with
      | refl => exact .inl hv
      | step o e _ => exact False.elim (valueNoStep hv e)
  have askSafe {f : Term} (hf : Value f)
      (p : ∀ n, Acc StepRel (.app f (numeral n)) ∧ AllProgress (.app f (numeral n))) :
      Acc StepRel (.ask f) ∧ AllProgress (.ask f) := by
    constructor
    · constructor; intro u hu; obtain ⟨o,e⟩:=hu
      obtain ⟨n,_,rfl⟩:=askStep hf e
      exact (p n).1
    · intro u hu; cases hu with
      | refl => exact .inr ⟨some 0,_,.reply 0 hf⟩
      | step o e rest =>
        obtain ⟨n,_,rfl⟩:=askStep hf e
        exact (p n).2 _ rest
  induction h with
  | zero h v => exact ⟨accSilent h (valueSafe v).1,progressSilent h (valueSafe v).2⟩
  | succ h v c ih => exact ⟨accSilent h (askSafe v ih).1,progressSilent h (askSafe v ih).2⟩
  | limit h v c ih => exact ⟨accSilent h (askSafe v ih).1,progressSilent h (askSafe v ih).2⟩

def decoratedRank : Decorated → Ordinal.{0}
  | .leaf _ => 0
  | .succ _ d => decoratedRank d+1
  | .limit _ _ ds => ⨆ n, decoratedRank (ds n)+1

theorem DDialogue.rank {d : Decorated} {t : Term} (h : DDialogue d t)
    (q : QuietState) (e : Silent t q.val) :
    NativeConcreteOrdinal.sourceOrdinalRank source q=decoratedRank d := by
  induction h generalizing q with
  | zero hs hv =>
    have eq := silentDet hs e (valueQuiet hv) q.property.2.2
    have ha : active q=false := by
      cases b : active q with
      | false => rfl
      | true => exact False.elim ((activeIff q).1 b (eq ▸ hv))
    exact (NativeConcreteOrdinal.sourceOrdinalSpec source).1 q ha
  | @succ a d t f hs hf hc ih =>
    have eq := silentDet hs e (askQuiet hf) q.property.2.2
    have ha : active q=true := (activeIff q).2 (fun hv=>valueNoStep (eq.symm ▸ hv) (.reply 0 hf))
    rw [(NativeConcreteOrdinal.sourceOrdinalSpec source).2 q ha]
    change (⨆ i, NativeConcreteOrdinal.sourceOrdinalRank source (queryAt q (diagPair i).1)+1)=_
    have child (n : Nat) : NativeConcreteOrdinal.sourceOrdinalRank source (queryAt q n)=decoratedRank d := by
      obtain ⟨u,h,hr⟩:=queryAtMacro q n ha
      rw [←eq] at h
      cases (selectedDet h (.reply n hf))
      exact ih n _ hr
    simp only [decoratedRank,child]
    exact le_antisymm (Ordinal.iSup_le fun _=>le_rfl) (Ordinal.le_iSup _ 0)
  | @limit a c ds t f hs hf hc ih =>
    have eq := silentDet hs e (askQuiet hf) q.property.2.2
    have ha : active q=true := (activeIff q).2 (fun hv=>valueNoStep (eq.symm ▸ hv) (.reply 0 hf))
    rw [(NativeConcreteOrdinal.sourceOrdinalSpec source).2 q ha]
    change (⨆ i, NativeConcreteOrdinal.sourceOrdinalRank source (queryAt q (diagPair i).1)+1)=_
    have child (n : Nat) : NativeConcreteOrdinal.sourceOrdinalRank source (queryAt q n)=decoratedRank (ds n) := by
      obtain ⟨u,h,hr⟩:=queryAtMacro q n ha
      rw [←eq] at h
      cases (selectedDet h (.reply n hf))
      exact ih n _ hr
    simp only [decoratedRank,child]
    apply le_antisymm
    · exact Ordinal.iSup_le fun i=>Ordinal.le_iSup _ (diagPair i).1
    · apply Ordinal.iSup_le
      intro n
      obtain ⟨i,hi⟩:=diagPair_surj n 0
      apply le_trans _ (Ordinal.le_iSup (fun i=>decoratedRank (ds (diagPair i).1)+1) i)
      rw [hi]

#print axioms DDialogue.safe
#print axioms DDialogue.rank
end
end NativeLongAsk.IterativeCollapseTerms
