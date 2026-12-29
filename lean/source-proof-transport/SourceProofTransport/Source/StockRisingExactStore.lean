import SourceProofTransport.Source.StockRankRisingInventory

/-! Typed store invariant for arbitrary finite ascending batches.
A higher cell names earlier children by their exact allocated ids, not by
proof values. No solved higher literal or full scheduler run is input. -/
namespace StockRisingExactStore
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockTermRelationBuckets StockBucketOrderedFill
open StockBucketTinyProof StockRankRisingInventory

structure Store (k : Nat) (D : List Done) (past : List Job) : Prop where
  owners : D.map Done.job = past
  audit : ∀ d ∈ D, d.tree.audit k d.job.request.roof = true
  distinct : (past.map Job.id).Nodup

theorem lookupMem {d : Done} {D : List Done}
    (unique : (D.map (fun l : Done => l.job.id)).Nodup) (mem : d ∈ D) :
    lookup d.job.id D = some d := by
  induction D with
  | nil => simp at mem
  | cons q qs ih =>
    have hd := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with hq | ht
    · subst q
      simp [lookup]
    · have oldID : d.job.id ∈ qs.map (fun l : Done => l.job.id) := List.mem_map.mpr ⟨d,ht,rfl⟩
      have neq : q.job.id ≠ d.job.id := by
        intro e
        apply hd.1
        change q.job.id ∈ qs.map (fun l : Done => l.job.id)
        rw [e]
        exact oldID
      have stem := ih hd.2 ht
      simpa [lookup,neq] using stem

theorem lookupFresh {D : List Done} {i : Nat}
    (unused : i ∉ D.map (fun l : Done => l.job.id)) : lookup i D = none := by
  induction D with
  | nil => rfl
  | cons q qs ih =>
    have notIn : i ∉ qs.map (fun l : Done => l.job.id) := fun h => unused (List.Mem.tail _ h)
    have neq : q.job.id ≠ i := fun e => unused (e ▸ List.Mem.head _)
    simpa [lookup,neq] using ih notIn

theorem Store.forOwner {k : Nat} {D : List Done} {past : List Job} (s : Store k D past)
    (j : Job) (found : j ∈ past) :
    ∃ p, lookup j.id D = some ⟨j,p⟩ ∧ p.audit k j.request.roof = true := by
  rw [← s.owners] at found
  obtain ⟨d,mem,owner⟩ := List.mem_map.mp found
  have uniq : (D.map (fun l : Done => l.job.id)).Nodup := by
    have hm : D.map (fun l : Done => l.job.id) = past.map Job.id := by
      simpa only [List.map_map,Function.comp_def] using congrArg (List.map Job.id) s.owners
    rw [hm]
    exact s.distinct
  have at' := lookupMem uniq mem
  have ck := s.audit d mem
  cases d
  subst j
  exact ⟨_,at',ck⟩

theorem Store.unused {k : Nat} {D : List Done} {past : List Job} (s : Store k D past) {i : Nat}
    (fresh : i ∉ past.map Job.id) : lookup i D = none := by
  apply lookupFresh
  have hm : D.map (fun l : Done => l.job.id) = past.map Job.id := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Job.id) s.owners
  rwa [hm]

theorem Store.extend {k : Nat} {D : List Done} {past : List Job} (s : Store k D past) {j : Job} {p : Tree}
    (fresh : j.id ∉ past.map Job.id) (check : p.audit k j.request.roof = true) :
    Store k (⟨j,p⟩::D) (j::past) := by
  refine ⟨congrArg (j::·) s.owners,?_,List.nodup_cons.mpr ⟨fresh,s.distinct⟩⟩
  intro a ha
  rcases List.mem_cons.mp ha with first | tail
  · subst a
    exact check
  · exact s.audit a tail

def Headers (k : Nat) (past : List Job) : Nat → List Request → Prop
  | _,[] => True
  | i,r::rs => TypedRequest k r ∧ Job.mk i r ∈ past ∧ Headers k past (i+1) rs

theorem headersPicks {k : Nat} {D : List Done} {past : List Job} (s : Store k D past)
    {n : Nat} {rs : List Request} (h : Headers k past n rs) : Picks k D n rs := by
  induction rs generalizing n with
  | nil => exact True.intro
  | cons r rs ih =>
    exact ⟨h.1,s.forOwner ⟨n,r⟩ h.2.1,ih h.2.2⟩

/-- Static earlier-owner admission, with actual allocated child vector and
typed dry shape. No requirement that the full solver succeeds. -/
inductive StockCell (k rank : Nat) (past : List Job) : Cell → Prop where
  | ground {j : Job} {p : Tree} :
    rank = 0 → j.id ∉ past.map Job.id → NatPremises k j.request p →
    StockCell k rank past ⟨j,.nat,[]⟩
  | higher {j : Job} {p : Sketch} {rs : List Request} {A B : Agenda} {ids : List Job} :
    j.request.sort.level = rank → rank ≠ 0 → j.id ∉ past.map Job.id →
    Shape k rank j.request.roof p rs → well k j.request.roof = true →
    allocAll A rs = some (B,ids) → Headers k past A.next rs →
    StockCell k rank past ⟨j,.higher p,ids⟩

theorem localReal {k rank : Nat} {D : List Done} {past : List Job} {c : Cell}
    (b : Store k D past) (h : StockCell k rank past c) :
    ∃ p, solveOne k rank D c = some (⟨c.owner,p⟩::D) ∧
      Store k (⟨c.owner,p⟩::D) (c.owner::past) := by
  cases h with
  | ground eq fresh witness =>
    subst rank
    exact ⟨_,solveZeroCell witness (b.unused fresh),b.extend fresh witness.checked⟩
  | higher d hn fresh shape roof code headers =>
    obtain ⟨p,step,check⟩ := solvePreparedHigher d hn (b.unused fresh) shape roof code (headersPicks b headers)
    exact ⟨p,step,b.extend fresh check⟩

inductive Batch (k rank : Nat) : List Job → List Cell → List Job → Prop where
  | nil (past : List Job) : Batch k rank past [] past
  | cons {past final : List Job} {c : Cell} {cs : List Cell} :
    StockCell k rank past c → Batch k rank (c.owner::past) cs final → Batch k rank past (c::cs) final

theorem batchReal {k rank : Nat} {past final : List Job} {D : List Done} {cs : List Cell}
    (bs : Batch k rank past cs final) (start : Store k D past) :
    ∃ D', cs.foldlM (solveOne k rank) D = some D' ∧ Store k D' final ∧
      D'.length = D.length+cs.length := by
  induction bs generalizing D with
  | nil past => exact ⟨D,rfl,start,(Nat.add_zero _).symm⟩
  | @cons past final c cs cell tail ih =>
    obtain ⟨p,step,mid⟩ := localReal start cell
    obtain ⟨buf,next,done,num⟩ := ih mid
    refine ⟨buf,?_,done,?_⟩
    · rw [List.foldlM_cons]
      change (solveOne k rank D c).bind _ = _
      rw [step,Option.bind_some,next]
    · simp only [List.length_cons] at num ⊢
      omega


/-- A graded static inventory tape is enough to build the exact actual
ascending output; it supplies no rows of solved high proof bytes. -/
inductive Graded (k : Nat) : Nat → List Job → List (List Cell) → List Job → Prop where
  | nil (rank : Nat) (prior : List Job) : Graded k rank prior [] prior
  | cons {rank : Nat} {prior mid fin : List Job} {b : List Cell} {bs : List (List Cell)} :
    Batch k rank prior b mid → Graded k (rank+1) mid bs fin → Graded k rank prior (b::bs) fin

theorem gradedReal {k rank : Nat} {D : List Done} {prior fin : List Job} {bs : List (List Cell)}
    (g : Graded k rank prior bs fin) (start : Store k D prior) :
    ∃ D', rising k bs rank D = some D' ∧ Store k D' fin ∧
      D'.length = D.length+(bs.map List.length).sum := by
  induction g generalizing D with
  | nil _ _ => exact ⟨D,rfl,start,(Nat.add_zero _).symm⟩
  | cons now _ ih =>
    obtain ⟨D',step,mid,count⟩ := batchReal now start
    obtain ⟨F,tail,end',paid⟩ := ih mid
    refine ⟨F,?_,end',?_⟩
    · simp [rising,step,tail]
    · simp only [List.map_cons,List.sum_cons]
      omega

end StockRisingExactStore
