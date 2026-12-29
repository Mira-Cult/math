import SourceProofTransport.Source.StockLegacyPhase

/-! End of the unchanged descending scan: every request has been installed
at one ordered rank, with a proof of its original lower child vector. -/
namespace StockLegacyDescending
open StockRelationBuckets StockLegacyBucketOps StockLegacyPhase
open StockLegacyBucketShape StockLegacyReadClosure
open StockSealedRelation (Request)
open Z3Source RichGentzen

theorem init {k slots : Nat} {rs : List Request}
    (ready : ∀ r ∈ rs, Ready k r) (fit : ∀ r ∈ rs, r.sort.level < slots) :
    let A : Agenda := ⟨0,List.replicate slots [],List.replicate slots []⟩
    ∃ B, allocAll A rs = some (B,jobsFrom 0 rs) ∧ Phase k slots slots B [] ∧
      (allOwners B []).Perm (jobsFrom 0 rs) := by
  let A : Agenda := ⟨0,List.replicate slots [],List.replicate slots []⟩
  have ord : Ordered level 0 A.pending := orderedEmpty level slots 0
  obtain ⟨B,e,num,still,l,places,flat⟩ := alloc (A := A) ord
    (fun r m => by simpa [A] using fit r m)
  have pe : A.pending.flatten = [] := by simp [A]
  have se : B.sealed.flatten = [] := by rw [still]; simp [A]
  have owners : (allOwners B []).Perm (jobsFrom 0 rs) := by
    simpa [allOwners,A,pe,se] using flat
  have idRange : ((allOwners B []).map Job.id).Perm (List.range B.next) := by
    rw [num]
    exact (owners.map _).trans (by simpa [A] using idsExt 0 rs)
  refine ⟨B,e,⟨l.trans (by simp [A]),by simp [still,A],places,?_ ,?_,by simp,?_,?_,?_,idRange⟩,owners⟩
  · rw [still]; exact orderedEmpty cellRank slots 0
  · intro j m
    have in' := flat.mem_iff.mp m
    rw [pe,List.append_nil] at in'
    exact fit _ (levelJobs in')
  · intro j m
    exact ready _ (levelJobs (owners.mem_iff.mp m))
  · simp [se]
  · simp [se]

theorem extract {k slots rank : Nat} {A : Agenda} (G : Phase k slots (rank+1) A []) (rk : rank < slots) :
    ∃ qs B, A.pending[rank]? = some qs ∧ put rank [] A.pending = some B.pending ∧
      B = {A with pending := B.pending} ∧ Phase k slots rank B qs ∧
      (allOwners A []).Perm (allOwners B qs) := by
  obtain ⟨qs,P,get',empty,l,pOrder,free,perm⟩ := erase (G.pLen.symm ▸ rk) G.pOrder
  let B : Agenda := {A with pending := P}
  have sem : (allOwners A []).Perm (allOwners B qs) := by
    have seq : A.pending.flatten.Perm (P.flatten++qs) := perm.trans List.perm_append_comm
    simpa [allOwners,B] using seq.append_right (A.sealed.flatten.map Cell.owner)
  refine ⟨qs,B,get',empty,rfl,⟨l.trans G.pLen,G.sLen,pOrder,G.sOrder,?_,?_,?_,G.cells,?_,?_⟩,sem⟩
  · intro j at'
    obtain ⟨_,rankFind,rankMem⟩ := whereRank pOrder at'
    have old : j ∈ A.pending.flatten := perm.mem_iff.mpr (List.mem_append_right _ at')
    have under := G.low j old
    by_cases fine : level j < rank
    · exact fine
    · have eq : level j = rank := by omega
      rw [eq,free] at rankFind
      have empty' := (Option.some.inj rankFind).symm
      rw [empty'] at rankMem
      cases rankMem
  · intro j m
    simpa using atBlock G.pOrder get' j m
  · intro j m
    exact G.ready j (sem.mem_iff.mpr m)
  · intro c visit j child
    exact sem.mem_iff.mp (G.edges c visit j child)
  · exact (sem.symm.map _).trans G.ids

theorem sweep {k slots n : Nat} {A : Agenda} (G : Phase k slots n A []) (cap : n ≤ slots) :
    ∃ B, descending k n A = some B ∧ Phase k slots 0 B [] ∧
      allOwners A [] ⊆ allOwners B [] := by
  induction n generalizing A with
  | zero => exact ⟨A,rfl,G,fun _ mem => mem⟩
  | succ n ih =>
    have nk : n < slots := by omega
    obtain ⟨qs,D,at',reset,eq,phase,keeping⟩ := extract G nk
    obtain ⟨E,fold',ready,kept⟩ := fold phase nk
    have one : prepareRank k n A = some E := by
      unfold prepareRank
      rw [at']
      change (put n [] A.pending).bind _ = _
      rw [reset]
      change qs.foldlM (prepareOne k n) {A with pending := D.pending} = _
      rw [← eq]
      exact fold'
    obtain ⟨B,run,out,after⟩ := ih ready (by omega)
    exact ⟨B,by simp [descending,one,run],out,fun _ mem => after (kept (keeping.mem_iff.mp mem))⟩

theorem pendingEmpty {k slots : Nat} {A : Agenda} (G : Phase k slots 0 A []) : A.pending.flatten = [] := by
  cases e : A.pending.flatten with
  | nil => rfl
  | cons r rs =>
    have bad := G.low r (by rw [e]; exact List.Mem.head _)
    omega

theorem ownSealed {k slots : Nat} {A : Agenda} (G : Phase k slots 0 A []) :
    allOwners A [] = A.sealed.flatten.map Cell.owner := by
  simp [allOwners,pendingEmpty G]

end StockLegacyDescending
