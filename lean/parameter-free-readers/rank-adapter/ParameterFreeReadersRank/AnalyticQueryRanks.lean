import ParameterFreeReadersRank.AnalyticUpper
import ParameterFreeReadersCoding.ChronologicalFullHistory

namespace ParameterFreeReaders
open Aperture.Bridge Aperture.KB Numeric CPS _root_.ParameterFreeReaders.Stream Ordinal
open Buchholz

/-- The actual query transcript of any original reader. The full
microstep run is a witness, rather than a freely chosen program. -/
def readerDrawPrefix (op : Op) (t : Term) (xs : List Nat) : Prop :=
  ∃ g c, streamPrefix g xs.length=xs ∧ Path op g (.eval t [] .done) 0 c xs.length

def readerHistoryWitness (op : Op) (t : Term) (replies labels : List Nat) : Prop :=
  ∃ g c, streamPrefix g replies.length=replies ∧ DrawUntil op g replies.length (.eval t [] .done) 0 labels c

theorem readerHistoryExists {op t xs} (h : readerDrawPrefix op t xs) :
    ∃ ys,readerHistoryWitness op t xs ys := by
  obtain ⟨g,c,hg,hp⟩:=h
  obtain ⟨ys,e,he⟩:=hp.until (Nat.zero_le _) (Nat.le_refl _)
  exact ⟨ys,g,e,hg,he⟩

theorem readerHistoryUnique {op t xs ys zs}
    (h : readerHistoryWitness op t xs ys) (h' : readerHistoryWitness op t xs zs) : ys=zs := by
  obtain ⟨g,c,hg,hy⟩:=h
  obtain ⟨g',c',hg',hz⟩:=h'
  exact (hy.unique hz (Buchholz.equalPrefixAgree (hg.trans hg'.symm))).1

theorem readerHistoryLegal {op t xs ys} (h : readerHistoryWitness op t xs ys) :
    History.Legal (LabelStep op) (.eval t [] .done) ys := by
  obtain ⟨_,_,_,he⟩:=h
  exact he.legal

theorem readerHistoryExtend {op t xs ys zs a}
    (h : readerHistoryWitness op t xs ys) (h' : readerHistoryWitness op t (xs++[a]) zs) :
    ∃ tail : List Nat,tail≠[] ∧ zs=ys++tail := by
  obtain ⟨g,c,hg,hy⟩:=h
  obtain ⟨g',c',hg',hz⟩:=h'
  obtain ⟨as,bs,e,he,ha,hb⟩:=hz.split (k:=xs.length) (Nat.zero_le _) (by simp)
  have hag:=Buchholz.equalPrefixAgree (hg.trans (Buchholz.streamPrefix_append_drop hg').symm)
  have hh:=(hy.unique ha hag).1
  exact ⟨bs,hb.nonempty (by simp),he.trans (by rw [hh])⟩

abbrev QueryHistory (op : Op) (t : Term) := {xs : List Nat // readerDrawPrefix op t xs}
def queryStep (op : Op) (t : Term) (u v : QueryHistory op t) : Prop := ∃ a,u.val=v.val++[a]

def queryRoot (op : Op) (t : Term) : QueryHistory op t := ⟨[],⟨fun _=>0,_,rfl,.refl _ _⟩⟩

noncomputable def queryFull (op : Op) (t : Term) (q : QueryHistory op t) : LegalHistory op t :=
  ⟨Classical.choose (readerHistoryExists q.property),readerHistoryLegal (Classical.choose_spec (readerHistoryExists q.property))⟩

theorem queryFullWitness (op : Op) (t : Term) (q : QueryHistory op t) :
    readerHistoryWitness op t q.val (queryFull op t q).val :=
  Classical.choose_spec (readerHistoryExists q.property)

theorem queryFullStep {op t} {u v : QueryHistory op t} (h : queryStep op t u v) :
    ∃ tail : List Nat,tail≠[] ∧ (queryFull op t u).val=(queryFull op t v).val++tail := by
  obtain ⟨a,he⟩:=h
  exact readerHistoryExtend (queryFullWitness op t v) (he ▸ queryFullWitness op t u)

theorem queryFullRoot (op : Op) (t : Term) :
    queryFull op t (queryRoot op t)=fullRoot op t := by
  apply Subtype.ext
  exact readerHistoryUnique (queryFullWitness op t (queryRoot op t)) ⟨fun _=>0,_,rfl,.stop _⟩

theorem queryStepWF {t a} (h : Typed [] t a) (op : Op) : WellFounded (queryStep op t) := by
  let w:=fullStepWF h op
  let F:=fun q=>@WellFounded.rank _ (fullStep op t) w (queryFull op t q)
  apply Subrelation.wf _ (InvImage.wf F Ordinal.lt_wf)
  intro u v hu
  change F u<F v
  unfold F
  obtain ⟨bs,hne,he⟩:=queryFullStep hu
  have hl:History.Legal (LabelStep op) (.eval t [] .done) ((queryFull op t v).val++bs):=he ▸ (queryFull op t u).property
  exact fullProperExtensionRank w (queryFull op t v) bs hne hl |> fun h=>by simpa only [←he] using h

noncomputable def queryRootRank {t a} (h : Typed [] t a) (op : Op) : Ordinal :=
  @WellFounded.rank _ (queryStep op t) (queryStepWF h op) (queryRoot op t)

theorem queryLeFull {t a} (h : Typed [] t a) (op : Op) :
    queryRootRank h op≤fullRootRank h op := by
  let w:=fullStepWF h op
  let := queryStepWF h op
  let F:=fun q=>@WellFounded.rank _ (fullStep op t) w (queryFull op t q)
  have hr:=rankBoundBy (queryStep op t) F (fun u v huv=>by
    obtain ⟨bs,hne,he⟩:=queryFullStep huv
    have hl:History.Legal (LabelStep op) (.eval t [] .done) ((queryFull op t v).val++bs):=he ▸ (queryFull op t u).property
    exact fullProperExtensionRank w (queryFull op t v) bs hne hl |> fun h=>by simpa only [←he] using h) (queryRoot op t)
  change queryRootRank h op≤F (queryRoot op t) at hr
  rw [show F (queryRoot op t)=fullRootRank h op from by unfold F fullRootRank; rw [queryFullRoot]] at hr
  exact hr

theorem Typed.analyticQueryRankUpper {t a} (h : Typed [] t a) (p : PR 3) :
    queryRootRank h (dispatch p)<Buchholz.countableBuchholzOrdinal :=
  (queryLeFull h _).trans_lt (h.analyticFullRankUpper p)

#print axioms queryLeFull
#print axioms Typed.analyticQueryRankUpper
end ParameterFreeReaders
