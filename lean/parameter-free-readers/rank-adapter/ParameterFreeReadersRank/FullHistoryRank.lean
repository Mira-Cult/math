import ParameterFreeReadersRank.ChronologicalReaderRank
import ParameterFreeReadersCoding.ChronologicalFullHistory

namespace ParameterFreeReaders
open Ordinal

theorem historyLegalPrefix {Node : Type} {Next : Node → Nat → Node → Prop} {root : Node}
    (as bs : List Nat) (h : History.Legal Next root (as++bs)) : History.Legal Next root as := by
  induction as generalizing root with
  | nil => trivial
  | cons a as ih =>
    obtain ⟨c,hc,hrest⟩ := h
    exact ⟨c,hc,ih hrest⟩

theorem KB.properExtension (as bs : List Nat) (hn : bs≠[]) : KB (as++bs) as := by
  induction as with
  | nil => cases bs with
    | nil => contradiction
    | cons => exact KB.extendRoot
  | cons a as ih => exact KB.same ih

theorem KB.listTrichotomy (as bs : List Nat) : KB as bs ∨ as=bs ∨ KB bs as := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact Or.inr (Or.inl rfl)
    | cons => exact Or.inr (Or.inr KB.extendRoot)
  | cons a as ih =>
    cases bs with
    | nil => exact Or.inl KB.extendRoot
    | cons b bs =>
      rcases lt_trichotomy a b with hab|rfl|hba
      · exact Or.inl (KB.smaller hab)
      · rcases ih bs with h|rfl|h
        · exact Or.inl (KB.same h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (KB.same h))
      · exact Or.inr (Or.inr (KB.smaller hba))

/-- Full execution history tree: every one-step extension is counted,
including all deterministic private instructions. -/
def fullStep (op : Op) (t : Term) (u v : LegalHistory op t) : Prop :=
  ∃ a, u.val=v.val++[a]

def historyKB (op : Op) (t : Term) (u v : LegalHistory op t) : Prop := KB u.val v.val

theorem fullStepWF {t A} (h : Typed [] t A) (op : Op) : WellFounded (fullStep op t) := by
  apply Subrelation.wf _ (closedReader_history_wf h op)
  intro u v hu
  obtain ⟨a,he⟩ := hu
  rw [he]
  exact KB.properExtension _ _ (by simp)

theorem historyKBWellOrder {t A} (h : Typed [] t A) (op : Op) :
    IsWellOrder (LegalHistory op t) (historyKB op t) where
  trichotomous a b ha hb := by
    rcases KB.listTrichotomy a.val b.val with h|h|h
    · exact False.elim (ha h)
    · exact Subtype.ext h
    · exact False.elim (hb h)
  wf := closedReader_history_wf h op

theorem rankBoundBy {α : Type} (r : α → α → Prop) [WellFounded r]
    (F : α → Ordinal) (h : ∀ x y, r x y → F x<F y) (x : α) :
    WellFounded.rank r x≤F x := by
  induction x using WellFounded.induction ‹WellFounded r› with
  | h x ih =>
    rw [WellFounded.rank_eq, Ordinal.iSup_le_iff]
    intro y
    exact Order.succ_le_of_lt ((ih y.val y.property).trans_lt (h _ _ y.property))

def fullRoot (op : Op) (t : Term) : LegalHistory op t := ⟨[],trivial⟩

noncomputable def fullRootRank {t A} (h : Typed [] t A) (op : Op) : Ordinal :=
  let wf : WellFounded (fullStep op t) := fullStepWF h op
  @WellFounded.rank _ (fullStep op t) wf (fullRoot op t)

theorem fullProperExtensionRank {op t} (wf : WellFounded (fullStep op t))
    (v : LegalHistory op t) (bs : List Nat) (hn : bs≠[])
    (hl : History.Legal (LabelStep op) (.eval t [] .done) (v.val++bs)) :
    @WellFounded.rank _ (fullStep op t) wf ⟨v.val++bs,hl⟩ <
      @WellFounded.rank _ (fullStep op t) wf v := by
  let := wf
  induction bs generalizing v with
  | nil => contradiction
  | cons a bs ih =>
    let w : LegalHistory op t := ⟨v.val++[a],historyLegalPrefix (v.val++[a]) bs (by simpa only [List.append_assoc,List.singleton_append] using hl)⟩
    have hw : WellFounded.rank (fullStep op t) w < WellFounded.rank (fullStep op t) v :=
      WellFounded.rank_lt_of_rel (show fullStep op t w v from ⟨a,rfl⟩)
    by_cases he : bs=[]
    · subst bs
      exact hw
    · have hl' : History.Legal (LabelStep op) (.eval t [] .done) (w.val++bs) := by
        simpa only [w,List.append_assoc,List.singleton_append] using hl
      have hi := ih w he hl'
      exact (by simpa only [w,List.append_assoc,List.singleton_append] using hi.trans hw)

theorem fullRankBelowKB {t A} (h : Typed [] t A) (op : Op) :
    let := historyKBWellOrder h op
    fullRootRank h op < Ordinal.type (historyKB op t) := by
  let := historyKBWellOrder h op
  let wf := fullStepWF h op
  let : WellFounded (fullStep op t) := wf
  have hr := rankBoundBy (fullStep op t) (Ordinal.typein (historyKB op t))
    (fun u v huv => (Ordinal.typein_lt_typein _).mpr (by
      obtain ⟨a,he⟩ := huv
      show KB u.val v.val
      rw [he]
      exact KB.properExtension _ _ (by simp))) (fullRoot op t)
  exact hr.trans_lt (Ordinal.typein_lt_type _ _)

end ParameterFreeReaders

namespace ParameterFreeReaders.Buchholz
open OrdinalAnalysis CPS

def replyWord (t : List (Batch × List Nat)) : List Nat :=
  t.map (fun q => q.2.headD 0)

theorem replyWordTranscript (g : Nat → Nat) (n : Nat) :
    replyWord (Chronological.transcript g n)=streamPrefix g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Chronological.transcript,prefixAppend]
    have he : replyWord (Chronological.transcript g n++[(Chronological.one n,[g n])]) =
        replyWord (Chronological.transcript g n)++[g n] := by simp [replyWord]
    rw [he,ih]

theorem ChronologicalReader.reachDrawPrefix {m k} (d : ChronologicalReader (presentationPR m k) m)
    {t : (Chronological.problem (CutLT m k)).Transcript} (h : d.cutActualReach t) :
    d.DrawPrefix (replyWord t) := by
  obtain ⟨g,he,hp⟩ := h
  rw [he,replyWordTranscript]
  exact hp

noncomputable def ChronologicalReader.fullOfTranscript {m k}
    (d : ChronologicalReader (presentationPR m k) m)
    (t : (Chronological.problem (CutLT m k)).Transcript) : LegalHistory d.op d.term := by
  classical
  exact if h : d.cutActualReach t then d.historyOf (replyWord t) (d.reachDrawPrefix h)
    else fullRoot d.op d.term

theorem ChronologicalReader.fullOfNil {m k} (d : ChronologicalReader (presentationPR m k) m) :
    d.fullOfTranscript []=fullRoot d.op d.term := by
  classical
  unfold ChronologicalReader.fullOfTranscript
  split
  · apply Subtype.ext
    exact d.historyOfNil _
  · rfl

theorem ChronologicalReader.fullOfStep {m k}
    (d : ChronologicalReader (presentationPR m k) m)
    {u t : (Chronological.problem (CutLT m k)).Transcript}
    (h : d.cutActualStep u t) :
    ∃ bs, bs≠[] ∧ (d.fullOfTranscript u).val=(d.fullOfTranscript t).val++bs := by
  have ht : d.cutActualReach t := by
    obtain ⟨g,q,hr,hq,he⟩ := (d.cutActualStepExact _ _).mp h
    exact (d.cutActualReachExact _).mpr ⟨g,hr⟩
  obtain ⟨a,rfl,hu⟩ := h
  unfold ChronologicalReader.fullOfTranscript
  rw [dite_eq_left ht,dite_eq_left hu]
  have he : replyWord (t++[(Chronological.one t.length,[a])])=replyWord t++[a] := by simp [replyWord]
  -- proof arguments are erased after the reply list equality
  have hh := d.historyOfAppend (replyWord t) a (d.reachDrawPrefix ht) (he ▸ d.reachDrawPrefix hu)
  simpa only [he] using hh

/-- The actual query rank of a checked reader never exceeds its actual
full microstep history rank. No abstract private-delay parameter is needed. -/
theorem ChronologicalReader.queryLeFull {m k} (d : ChronologicalReader (presentationPR m k) m)
    (wf : WellFounded d.cutActualStep) :
    @WellFounded.rank _ d.cutActualStep wf []≤fullRootRank d.level.typed d.op := by
  let := wf
  let w := fullStepWF d.level.typed d.op
  let F := fun t => @WellFounded.rank _ (fullStep d.op d.term) w (d.fullOfTranscript t)
  have hmono : ∀ u t, d.cutActualStep u t → F u<F t := by
    intro u t hu
    obtain ⟨bs,hne,he⟩ := d.fullOfStep hu
    have hh : History.Legal (LabelStep d.op) (.eval d.term [] .done) ((d.fullOfTranscript t).val++bs) := by
      rw [← he]
      exact (d.fullOfTranscript u).property
    have e : (d.fullOfTranscript u)=⟨(d.fullOfTranscript t).val++bs,hh⟩ := Subtype.ext he
    unfold F
    rw [e]
    exact fullProperExtensionRank w _ _ hne hh
  have h := rankBoundBy d.cutActualStep F hmono []
  unfold F at h
  rw [d.fullOfNil] at h
  exact h

#print axioms fullRankBelowKB
#print axioms ChronologicalReader.queryLeFull

end ParameterFreeReaders.Buchholz
