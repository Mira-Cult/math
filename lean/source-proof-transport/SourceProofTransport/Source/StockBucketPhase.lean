import SourceProofTransport.Source.StockBucketAgendaOps
import SourceProofTransport.Source.StockTypedBucketClosure

/-! Exact descent invariant of the existing bucket scheduler, with the
currently extracted rank's not-yet-prepared owners explicit. -/
namespace StockBucketPhase
open StockTermRelationBuckets StockBucketAgendaOps StockBucketOrderedFill
open StockSealedRelationTermSelf (Request Sketch)
open StockBucketTinyProof StockTypedBucketClosure
open Z3Source RichGentzen

def allOwners (A : Agenda) (todo : List Job) : List Job :=
  A.pending.flatten ++ todo ++ A.sealed.flatten.map Cell.owner

def cellRank (c : Cell) : Nat := level c.owner

inductive Article (k : Nat) : Cell → Prop where
  | zero {j : Job} {p : Tree} : NatPremises k j.request p → Article k ⟨j,.nat,[]⟩
  | higher {j : Job} {A B : Agenda} {sk : Sketch} {rs : List Request} {ids : List Job} :
    0 < cellRank ⟨j,.higher sk,ids⟩ → well k j.request.roof = true →
    Shape k j.request.sort.level j.request.roof sk rs → allocAll A rs = some (B,ids) →
    (∀ q ∈ rs, TypedRequest k q) → Article k ⟨j,.higher sk,ids⟩

theorem childRank {k : Nat} {c : Cell} (a : Article k c) {j : Job} (m : j ∈ c.children) :
    level j < cellRank c := by
  cases a with
  | zero _ => cases m
  | higher _ _ shape alloc' _ =>
    have num := (allocAllPinned alloc').2
    rw [num] at m
    exact StockBucketRosterProof.lowerOfRoster (shapeRoster shape) _ (levelJobs m)

structure Phase (k rank : Nat) (A : Agenda) (todo : List Job) : Prop where
  pLen : A.pending.length = k
  sLen : A.sealed.length = k
  pOrder : Ordered level 0 A.pending
  sOrder : Ordered cellRank 0 A.sealed
  low : ∀ j ∈ A.pending.flatten, level j < rank
  exactRank : ∀ j ∈ todo, level j = rank
  ready : ∀ j ∈ allOwners A todo, Ready k j.request
  cells : ∀ c ∈ A.sealed.flatten, Article k c
  edges : ∀ c ∈ A.sealed.flatten, ∀ j ∈ c.children, j ∈ allOwners A todo
  ids : ((allOwners A todo).map Job.id).Perm (List.range A.next)

theorem moveOwners {A B : Agenda} {j : Job} {qs fresh : List Job} {c : Cell}
    (head : c.owner = j)
    (pending : B.pending.flatten.Perm (fresh++A.pending.flatten))
    (sealed : B.sealed.flatten.Perm (c::A.sealed.flatten)) :
    (allOwners B qs).Perm (fresh++allOwners A (j::qs)) := by
  have a := (pending.append_right qs).append (sealed.map Cell.owner)
  have m := List.Perm.append_left (fresh++A.pending.flatten)
    (List.perm_middle (a := j) (l₁ := qs) (l₂ := A.sealed.flatten.map Cell.owner))
  simp only [allOwners,List.map_cons,head,List.append_assoc] at a m ⊢
  exact a.trans m

theorem finishOne {k rank : Nat} {A B : Agenda} {j : Job} {qs : List Job}
    {c : Cell} {rs : List Request} (G : Phase k rank A (j::qs))
    (head : c.owner = j) (new : Article k c)
    (source : ∀ v ∈ rs, Ready k v)
    (small : ∀ v ∈ rs, v.sort.level < rank)
    (children : c.children = jobsFrom A.next rs)
    (next' : B.next = past A.next rs)
    (pLen : B.pending.length = k) (sLen : B.sealed.length = k)
    (pOrder : Ordered level 0 B.pending) (sOrder : Ordered cellRank 0 B.sealed)
    (pending : B.pending.flatten.Perm (jobsFrom A.next rs++A.pending.flatten))
    (sealed : B.sealed.flatten.Perm (c::A.sealed.flatten)) :
    Phase k rank B qs ∧ allOwners A (j::qs) ⊆ allOwners B qs := by
  let fresh := jobsFrom A.next rs
  have owners := moveOwners (qs := qs) (fresh := fresh) head pending sealed
  refine ⟨⟨pLen,sLen,pOrder,sOrder,?_,?_,?_,?_,?_,?_⟩,fun _ hit =>
    owners.mem_iff.mpr (List.mem_append_right _ hit)⟩
  · intro v m
    exact (List.mem_append.mp (pending.mem_iff.mp m)).elim (fun e => small _ (levelJobs e)) (G.low v)
  · intro v m
    exact G.exactRank v (List.Mem.tail _ m)
  · intro v m
    exact (List.mem_append.mp (owners.mem_iff.mp m)).elim (fun e => source _ (levelJobs e)) (G.ready v)
  · intro d m
    rcases List.mem_cons.mp (sealed.mem_iff.mp m) with eq | old
    · subst d
      exact new
    · exact G.cells d old
  · intro d m u mem
    apply owners.mem_iff.mpr
    rcases List.mem_cons.mp (sealed.mem_iff.mp m) with eq | old
    · subst d
      rw [children] at mem
      exact List.mem_append_left _ mem
    · exact List.mem_append_right _ (G.edges d old u mem)
  · have m := owners.map Job.id
    rw [List.map_append] at m
    rw [next']
    exact m.trans (((G.ids).append_left (fresh.map Job.id)).trans (idsExt A.next rs))

theorem prepareZeroAny {k : Nat} {A : Agenda} {j : Job} {p : Tree} {Q : List (List Cell)}
    (cert : NatPremises k j.request p) (layout : push 0 ⟨j,.nat,[]⟩ A.sealed = some Q) :
    prepareOne k 0 A j = some {A with sealed := Q} := by
  obtain ⟨x,y,g,hd,hg,hp⟩ := cert.header
  have nk : ¬ k ≤ 0 := by have e := cert.positiveOrder; omega
  simp [prepareOne,cert.rankZero,SortTy.level,nk,hd,hg,hp,layout]

theorem step {k rank : Nat} {A : Agenda} {j : Job} {qs : List Job}
    (G : Phase k rank A (j::qs)) (rk : rank < k) :
    ∃ B, prepareOne k rank A j = some B ∧ Phase k rank B qs ∧ allOwners A (j::qs) ⊆ allOwners B qs := by
  have lv := G.exactRank j (List.Mem.head _)
  have here : j ∈ allOwners A (j::qs) :=
    List.mem_append_left _ (List.mem_append_right _ (List.Mem.head _))
  cases G.ready j here with
  | @zero _ p cert =>
    have zero : rank = 0 := by rw [← lv]; simp [level,cert.rankZero,SortTy.level]
    rw [zero] at G rk ⊢
    let c : Cell := ⟨j,.nat,[]⟩
    have pos : 0 < A.sealed.length := G.sLen.symm ▸ rk
    obtain ⟨Q,e,l,o,p⟩ := insert pos G.sOrder (x := c) (by exact lv.trans zero)
    let B : Agenda := {A with sealed := Q}
    exact ⟨B,prepareZeroAny cert e,
      finishOne (rs := []) G rfl (.zero cert) (by simp) (by simp) rfl rfl
        G.pLen (l.trans G.sLen) G.pOrder o (List.Perm.refl _) p⟩
  | @lower _ t sk rs sort fit wf prep shape typed ready =>
    have f : ∀ v ∈ rs, v.sort.level < rank := by
      intro v mem
      have sub := StockBucketRosterProof.lowerOfRoster (shapeRoster shape) v mem
      exact lv ▸ sub
    obtain ⟨D,m,n,keep,l,ord,P⟩ := alloc (rs := rs) G.pOrder (fun v hs => by
      rw [G.pLen]; exact Nat.lt_trans (f v hs) rk)
    let c : Cell := ⟨j,.higher sk,jobsFrom A.next rs⟩
    have rr : rank < D.sealed.length := by rw [keep,G.sLen]; exact rk
    have ds : Ordered cellRank 0 D.sealed := keep.symm ▸ G.sOrder
    obtain ⟨Q,e,sz,o,S⟩ := insert rr ds (x := c) (by simp [c,cellRank,lv])
    let B : Agenda := {D with sealed := Q}
    have advance := StockPrepareHigherOne.one sort lv rk prep (lv ▸ shape) m e
    have pos : 0 < cellRank c := by simp [c,cellRank,level,sort,SortTy.level]
    have proof : Article k c := .higher pos wf shape m typed
    have layer : Q.flatten.Perm (c::A.sealed.flatten) := by rwa [keep] at S
    exact ⟨B,advance,finishOne G rfl proof ready f rfl n (l.trans G.pLen)
      (sz.trans (keep ▸ G.sLen)) ord o P layer⟩

theorem fold {k rank : Nat} {A : Agenda} {qs : List Job}
    (G : Phase k rank A qs) (rk : rank < k) :
    ∃ B, qs.foldlM (prepareOne k rank) A = some B ∧ Phase k rank B [] ∧ allOwners A qs ⊆ allOwners B [] := by
  induction qs generalizing A with
  | nil => exact ⟨A,rfl,G,fun _ mem => mem⟩
  | cons r rs ih =>
    obtain ⟨D,e,F,owner⟩ := step G rk
    obtain ⟨B,b,proof,keep⟩ := ih F
    exact ⟨B,by simp [List.foldlM_cons,e,b,bind,Option.bind],proof,fun _ mem => keep (owner mem)⟩

end StockBucketPhase
