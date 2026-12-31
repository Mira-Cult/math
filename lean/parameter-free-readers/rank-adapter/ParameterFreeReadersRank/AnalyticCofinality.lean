import ParameterFreeReadersRank.AnalyticQueryRanks

namespace ParameterFreeReaders
open Aperture.Bridge Aperture.KB Numeric Ordinal OrdinalAnalysis
open Buchholz CPS

theorem Buchholz.ChronologicalReader.generalDrawPrefix {m k} (d : ChronologicalReader (presentationPR m k) m)
    {u : (Chronological.problem (CutLT m k)).Transcript} (h : d.cutActualReach u) :
    readerDrawPrefix d.op d.term (replyWord u) := by
  obtain ⟨g,c,hg,hp⟩:=d.reachDrawPrefix h
  exact ⟨g,c,hg,hp⟩

noncomputable def Buchholz.ChronologicalReader.queryOfTranscript {m k} (d : ChronologicalReader (presentationPR m k) m)
    (u : (Chronological.problem (CutLT m k)).Transcript) : QueryHistory d.op d.term := by
  classical
  exact if h:d.cutActualReach u then ⟨replyWord u,d.generalDrawPrefix h⟩ else queryRoot d.op d.term

theorem Buchholz.ChronologicalReader.queryOfNil {m k} (d : ChronologicalReader (presentationPR m k) m) :
    d.queryOfTranscript []=queryRoot d.op d.term := by
  classical
  unfold ChronologicalReader.queryOfTranscript
  by_cases h:d.cutActualReach []
  · rw [dite_eq_left h]; apply Subtype.ext; rfl
  · rw [dite_eq_right h]

theorem Buchholz.ChronologicalReader.queryOfStep {m k} (d : ChronologicalReader (presentationPR m k) m)
    {u v : (Chronological.problem (CutLT m k)).Transcript} (h : d.cutActualStep u v) :
    queryStep d.op d.term (d.queryOfTranscript u) (d.queryOfTranscript v) := by
  have hv : d.cutActualReach v := by
    obtain ⟨g,q,hr,hq,he⟩:=(d.cutActualStepExact _ _).mp h
    exact (d.cutActualReachExact _).mpr ⟨g,hr⟩
  obtain ⟨a,rfl,hu⟩:=h
  unfold ChronologicalReader.queryOfTranscript
  rw [dite_eq_left hv,dite_eq_left hu]
  exact ⟨a,by simp [replyWord]⟩

theorem Buchholz.ChronologicalReader.queryRankLeGeneral {m k} (d : ChronologicalReader (presentationPR m k) m)
    (wf : WellFounded d.cutActualStep) :
    @WellFounded.rank _ d.cutActualStep wf []≤queryRootRank d.level.typed d.op := by
  let := wf
  let w:=queryStepWF d.level.typed d.op
  let F:=fun u=>@WellFounded.rank _ (queryStep d.op d.term) w (d.queryOfTranscript u)
  have hm : ∀ u v,d.cutActualStep u v→F u<F v := by
    intro u v huv
    change @WellFounded.rank _ (queryStep d.op d.term) w (d.queryOfTranscript u)<@WellFounded.rank _ (queryStep d.op d.term) w (d.queryOfTranscript v)
    let := w
    exact WellFounded.rank_lt_of_rel (d.queryOfStep huv)
  have h:=rankBoundBy d.cutActualStep F hm []
  change _≤F [] at h
  rw [show F []=queryRootRank d.level.typed d.op from by unfold F queryRootRank; rw [d.queryOfNil]] at h
  exact h

/-- All three actual reader measures are taken over all closed,
accepted natural-result readers with arbitrary literal PR operation
dispatchers. This is the full grammar, not merely the lower family. -/
def allQueryRanks : Set Ordinal :=
  {α | ∃ t, ∃ h : Typed [] t .nat, ∃ p : PR 3, α=queryRootRank h (dispatch p)}
def allFullRanks : Set Ordinal :=
  {α | ∃ t, ∃ h : Typed [] t .nat, ∃ p : PR 3, α=fullRootRank h (dispatch p)}
def allHistoryTypes : Set Ordinal :=
  {α | ∃ t, ∃ h : Typed [] t .nat, ∃ p : PR 3,
    let := positivePRHistoryWO p h.analyticCompilation.acyclic h.analyticCompilation.positive
    α=Ordinal.type (PRHistoryRelation p t)}

theorem positiveQueryRankLeGeneral (m k : Nat) (hm : 0<m) (hk : 0<k) :
    positiveRankValue m k hm hk≤queryRootRank (positiveCutReader m k hm hk).level.typed (positiveCutReader m k hm hk).op := by
  let d:=positiveCutReader m k hm hk
  let wf : WellFounded d.cutActualStep := d.cutActualRelation ▸
    ReadingAdversary.correct_wf (Chronological.correct (CutLT m k) (presentationWF m k hm hk))
  exact d.queryRankLeGeneral wf

theorem allQueryRanksSup : IsLUB allQueryRanks countableBuchholzOrdinal := by
  constructor
  · rintro a ⟨t,h,p,rfl⟩
    exact (h.analyticQueryRankUpper p).le
  · intro b hb
    apply le_of_not_gt
    intro h
    obtain ⟨m,k,hm,hk,hq,_,_⟩:=positiveAllMeasuresCofinal b h
    let d:=positiveCutReader m k hm hk
    let p:=combinedDispatcher (positiveSource m k) (presentationPR m k)
    have hd : d.op=dispatch p:=rfl
    have hm' : queryRootRank d.level.typed (dispatch p)∈allQueryRanks:=⟨d.term,d.level.typed,p,rfl⟩
    have hq':=positiveQueryRankLeGeneral m k hm hk
    change positiveRankValue m k hm hk≤queryRootRank d.level.typed d.op at hq'
    rw [hd] at hq'
    exact (not_lt_of_ge (hb hm')) (hq.trans_le hq')

theorem allFullRanksSup : IsLUB allFullRanks countableBuchholzOrdinal := by
  constructor
  · rintro a ⟨t,h,p,rfl⟩
    exact (h.analyticFullRankUpper p).le
  · intro b hb
    apply le_of_not_gt
    intro h
    obtain ⟨m,k,hm,hk,_,hf,_⟩:=positiveAllMeasuresCofinal b h
    let d:=positiveCutReader m k hm hk
    let p:=combinedDispatcher (positiveSource m k) (presentationPR m k)
    have hm' : positiveFullRank m k hm hk∈allFullRanks:=⟨d.term,d.level.typed,p,rfl⟩
    exact (not_lt_of_ge (hb hm')) hf

theorem allHistoryTypesSup : IsLUB allHistoryTypes countableBuchholzOrdinal := by
  constructor
  · rintro a ⟨t,h,p,rfl⟩
    exact (h.analyticHistoryBelowCountable p).le
  · intro b hb
    apply le_of_not_gt
    intro h
    obtain ⟨m,k,hm,hk,_,_,hh⟩:=positiveAllMeasuresCofinal b h
    let d:=positiveCutReader m k hm hk
    let p:=combinedDispatcher (positiveSource m k) (presentationPR m k)
    let hd:=d.level.typed
    let := positivePRHistoryWO p hd.analyticCompilation.acyclic hd.analyticCompilation.positive
    let := historyKBWellOrder hd (dispatch p)
    have hm' : Ordinal.type (PRHistoryRelation p d.term)∈allHistoryTypes:=⟨d.term,hd,p,rfl⟩
    have ht : positiveHistoryType m k hm hk ≤ Ordinal.type (PRHistoryRelation p d.term) := hd.analyticLegalHistoryLePR p
    exact (not_lt_of_ge (hb hm')) (hh.trans_le ht)

#print axioms allQueryRanksSup
#print axioms allFullRanksSup
#print axioms allHistoryTypesSup
end ParameterFreeReaders
