import SourceProofTransport.Source.StockBucketDescending
import SourceProofTransport.Source.StockRisingExactStore

/-! Ascending replay is obtained from the real sealed descending inventory.
No output Tree is presumed for any nonzero rank; lower lookup is by
fresh id, with exact original Request in its signed roof. -/
namespace StockBucketAscending
open StockTermRelationBuckets StockBucketAgendaOps StockBucketPhase StockBucketDescending
open StockBucketOrderedFill StockRisingExactStore
open StockSealedRelationTermSelf (Request)
open Z3Source RichGentzen

theorem headers {k : Nat} {prior : List Job} {rs : List Request} {i : Nat}
    (typed : ∀ q ∈ rs, TypedRequest k q) (seen : ∀ j ∈ jobsFrom i rs, j ∈ prior) :
    Headers k prior i rs := by
  induction rs generalizing i with
  | nil => exact True.intro
  | cons r rs ih =>
    exact ⟨typed r (List.Mem.head _),seen ⟨i,r⟩ (List.Mem.head _),
      ih (fun q m => typed q (List.Mem.tail _ m)) (fun j m => seen j (List.Mem.tail _ m))⟩

theorem cursor {k rank : Nat} {todo tail : List Cell} {prior all : List Job}
    (seen : (prior++(todo++tail).map Cell.owner).Perm all)
    (distinct : (all.map Job.id).Nodup)
    (atRank : ∀ c ∈ todo, cellRank c = rank)
    (after : ∀ c ∈ tail, rank ≤ cellRank c)
    (good : ∀ c ∈ todo, Article k c)
    (linked : ∀ c ∈ todo, ∀ j ∈ c.children, j ∈ all) :
    ∃ next, Batch k rank prior todo next ∧
      (next++tail.map Cell.owner).Perm all := by
  induction todo generalizing prior with
  | nil => exact ⟨prior,.nil _,seen⟩
  | cons c cs ih =>
    have group : (c.owner::prior++(cs++tail).map Cell.owner).Perm all :=
      (List.perm_middle (a := c.owner) (l₁ := prior) (l₂ := (cs++tail).map Cell.owner)).symm.trans seen
    have unique := (group.map Job.id).symm.nodup distinct
    have fresh : c.owner.id ∉ prior.map Job.id := by
      intro m
      apply (List.nodup_cons.mp unique).1
      obtain ⟨j,at',eq⟩ := List.mem_map.mp m
      exact List.mem_map.mpr ⟨j,List.mem_append_left _ at',eq⟩
    have ch : ∀ j ∈ c.children, j ∈ prior := by
      intro j m
      have C := good c (List.Mem.head _)
      have smaller := childRank C m
      have here := atRank c (List.Mem.head _)
      have full := seen.mem_iff.mpr (linked c (List.Mem.head _) j m)
      rcases List.mem_append.mp full with old | later
      · exact old
      · obtain ⟨q,occ,eq⟩ := List.mem_map.mp later
        subst j
        have high : rank ≤ cellRank q := (List.mem_append.mp occ).elim
          (fun w => Nat.le_of_eq (atRank q w).symm) (after q)
        exact False.elim (by change cellRank q < cellRank c at smaller; omega)
    have row : StockCell k rank prior c := by
      cases good c (List.Mem.head _) with
      | zero T =>
        have eq : rank = 0 := by
          rw [← atRank _ (List.Mem.head _)]
          simp [cellRank,level,T.rankZero,SortTy.level]
        exact .ground eq fresh T
      | @higher j A B sk rs ids positive wf shape alloc typed =>
        have exactRank := atRank _ (List.Mem.head _)
        have n : rank ≠ 0 := by omega
        have h : Headers k prior A.next rs := by
          apply headers typed
          intro child mem
          apply ch
          change child ∈ ids
          rwa [(allocAllPinned alloc).2]
        exact .higher exactRank n fresh (exactRank ▸ shape) wf alloc h
    obtain ⟨last,rest,perm⟩ := ih (prior := c.owner::prior) group
      (fun q m => atRank q (List.Mem.tail _ m)) (fun q m => good q (List.Mem.tail _ m))
      (fun q m => linked q (List.Mem.tail _ m))
    exact ⟨last,.cons row rest,perm⟩

theorem nondecreasing {base : Nat} {bs : List (List Cell)} (ordered : Ordered cellRank base bs)
    (c : Cell) (m : c ∈ bs.flatten) : base ≤ cellRank c := by
  obtain ⟨b,mB,bC⟩ := List.mem_flatten.mp m
  obtain ⟨i,look⟩ := List.getElem?_of_mem mB
  have q := atBlock ordered look c bC
  omega

theorem grades {k base : Nat} {bs : List (List Cell)} {prior all : List Job}
    (ord : Ordered cellRank base bs)
    (seen : (prior++bs.flatten.map Cell.owner).Perm all)
    (distinct : (all.map Job.id).Nodup)
    (good : ∀ c ∈ bs.flatten, Article k c)
    (linked : ∀ c ∈ bs.flatten, ∀ j ∈ c.children, j ∈ all) :
    ∃ next, Graded k base prior bs next ∧ next.Perm all := by
  induction bs generalizing base prior with
  | nil => exact ⟨prior,.nil _ _,by simpa using seen⟩
  | cons b bs ih =>
    obtain ⟨mid,now,keep⟩ := cursor (k := k) (rank := base) (todo := b) (tail := bs.flatten)
      seen distinct ord.1 (fun c m => Nat.le_trans (Nat.le_succ _) (nondecreasing ord.2 c m))
      (fun c m => good c (List.mem_append_left _ m)) (fun c m => linked c (List.mem_append_left _ m))
    obtain ⟨last,later,out⟩ := ih ord.2 keep (fun c m => good c (List.mem_append_right _ m))
      (fun c m => linked c (List.mem_append_right _ m))
    exact ⟨last,.cons now later,out⟩

theorem original {k : Nat} {A : Agenda} (G : Phase k 0 A []) :
    ∃ D, rising k A.sealed 0 [] = some D ∧ D.length = A.next ∧
      ∀ j ∈ allOwners A [], ∃ p, lookup j.id D = some ⟨j,p⟩ ∧
        p.audit k j.request.roof = true := by
  have own := ownSealed G
  have nodup : ((allOwners A []).map Job.id).Nodup := G.ids.symm.nodup List.nodup_range
  have props : ([]++A.sealed.flatten.map Cell.owner).Perm (allOwners A []) := by
    rw [own,List.nil_append]
  obtain ⟨fin,tape,owners⟩ := grades G.sOrder props nodup G.cells G.edges
  have start : Store k [] [] := ⟨rfl,by simp,by simp⟩
  obtain ⟨D,run,store,_⟩ := gradedReal tape start
  have proj := store.owners
  have count := (owners.map Job.id).trans G.ids
  have n : D.length = A.next := by
    have f := count.length_eq
    simp only [List.length_map,List.length_range] at f
    have h := congrArg List.length proj
    simp only [List.length_map] at h
    exact h.trans f
  exact ⟨D,run,n,fun j m => store.forOwner j (owners.mem_iff.mpr m)⟩

end StockBucketAscending
