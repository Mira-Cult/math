import SourceProofTransport.Source.StockBucketTinyProof

/-! Private unrun theorem about the actual allocator and actual filler.
No solved lower row is manufactured here; this is the structural bridge
from checked lower receipts to an exactly addressed higher literal. -/
namespace StockBucketOrderedFill
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockTermRelationBuckets

/-- Contiguous occurrence numbering, not deduplication by request text. -/
def past : Nat → List Request → Nat
  | i,[] => i
  | i,_::rs => past (i+1) rs

def jobsFrom : Nat → List Request → List Job
  | _,[] => []
  | i,r::rs => Job.mk i r :: jobsFrom (i+1) rs

theorem jobsAppend (rs ts : List Request) (i : Nat) :
    jobsFrom i (rs++ts) = jobsFrom i rs ++ jobsFrom (past i rs) ts := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih => simp [jobsFrom,past,ih]

/-- This theorem applies to the real stateful allocation, not just an
example vector hand-numbered in the statement. -/
theorem allocAllPinned {A B : Agenda} {rs : List Request} {js : List Job}
    (h : allocAll A rs = some (B,js)) :
    B.next = past A.next rs ∧ js = jobsFrom A.next rs := by
  induction rs generalizing A B js with
  | nil =>
    have e : (A,([] : List Job)) = (B,js) :=
      Option.some.inj (by simpa only [allocAll] using h)
    have eB : A = B := congrArg Prod.fst e
    have ei : ([] : List Job) = js := congrArg Prod.snd e
    subst B
    subst js
    exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    let j := Job.mk A.next r
    cases hp : push r.sort.level j A.pending with
    | none =>
      have e : allocate A r = none := by simp [allocate,j,hp]
      simp [allocAll,e] at h
    | some P =>
      let A' : Agenda := {A with next := A.next+1, pending := P}
      have e : allocate A r = some (A',j) := by simp [allocate,j,hp,A']
      cases ht : allocAll A' rs with
      | none => simp [allocAll,e,ht] at h
      | some out =>
        rcases out with ⟨B',js'⟩
        have eq : (B',j::js') = (B,js) :=
          Option.some.inj (by simpa [allocAll,e,ht] using h)
        have eB : B' = B := congrArg Prod.fst eq
        have ei : j::js' = js := congrArg Prod.snd eq
        subst B
        subst js
        obtain ⟨hn,hjs⟩ := ih ht
        exact ⟨by simpa only [past,A'] using hn,
          by simpa only [jobsFrom,j,A'] using congrArg (j :: ·) hjs⟩

/-- Typed distinct fields of the actual request header, including exact
negative index in the ordered literal bracket. No proof is mentioned. -/
structure TypedRequest (k : Nat) (r : Request) : Prop where
  roof : well k r.roof = true
  header : ∃ x y g : E, r.d.ends = some (x,y) ∧ goal r.sort r.mode x y = some g ∧
    OK k [] x (.obj r.sort.level) ∧ OK k [] y (.obj r.sort.level) ∧
    r.roof[r.negativePort]? = some (neg g)

/-- The old database must contain the actual receipt for each allocated
id. The room is the authored r.roof, not a newly chosen equivalent room. -/
def Picks (k : Nat) (D : List Done) : Nat → List Request → Prop
  | _,[] => True
  | i,r::rs =>
    TypedRequest k r ∧
    (∃ t, lookup i D = some ⟨⟨i,r⟩,t⟩ ∧ t.audit k r.roof = true) ∧
    Picks k D (i+1) rs

theorem picksAppend (k : Nat) (D : List Done) (rs ts : List Request) (i : Nat) :
    Picks k D i (rs++ts) ↔ Picks k D i rs ∧ Picks k D (past i rs) ts := by
  induction rs generalizing i with
  | nil => simp [Picks,past]
  | cons r rs ih => simp [Picks,past,ih,and_assoc]

theorem picksTyped {k : Nat} {D : List Done} {i : Nat} {rs : List Request}
    (h : Picks k D i rs) : ∀ r ∈ rs, TypedRequest k r := by
  induction rs generalizing i with
  | nil => simp
  | cons a rs ih =>
    intro r hr
    rcases List.mem_cons.mp hr with e | tail
    · subst r
      exact h.1
    · exact ih h.2.2 _ tail

/-- These are the literal non-hole head conditions checked by Tree.check.
The ordered premises in each constructor spell out the precise roofs.
Only holes require a lower rank; neither Fresh nor AndF creates one by
itself. The tree constructors use membership; actual role indexing is
carried by the typed hole headers and separately by the source sidecar. -/
inductive Shape (k rank : Nat) : Br → Sketch → List Request → Prop where
  | ready {C : Br} (t : Tree) (ok : t.check k C = true) : Shape k rank C (.ready t) []
  | hole (r : Request) (lower : r.sort.level < rank) : Shape k rank r.roof (.hole r) [r]
  | notT {C p rs} (a : E) (h : pos (.neg a) ∈ C)
      (tail : Shape k rank (neg a::C) p rs) : Shape k rank C (.notT a p) rs
  | notF {C p rs} (a : E) (h : neg (.neg a) ∈ C)
      (tail : Shape k rank (pos a::C) p rs) : Shape k rank C (.notF a p) rs
  | andT {C p rs} (a b : E) (h : pos (.conj a b) ∈ C)
      (tail : Shape k rank (pos a::pos b::C) p rs) : Shape k rank C (.andT a b p) rs
  | andF {C p q rs ts} (a b : E) (h : neg (.conj a b) ∈ C)
      (left : Shape k rank (neg a::C) p rs) (right : Shape k rank (neg b::C) q ts) :
      Shape k rank C (.andF a b p q) (rs++ts)
  | allT {C p rs} (s : Nat) (a w : E) (h : pos (.all s a) ∈ C)
      (ty : OK k [] w (.obj s))
      (tail : Shape k rank (pos (E.plug w 0 a)::C) p rs) :
      Shape k rank C (.allT s a w p) rs
  | fresh {C p rs} (s : Nat) (a : E) (n : Nat) (h : neg (.all s a) ∈ C)
      (f : bound C ≤ n) (tail : Shape k rank (neg (E.plug (.p s n) 0 a)::C) p rs) :
      Shape k rank C (.fresh s a n p) rs

theorem shapeRoster {k rank : Nat} {C : Br} {p : Sketch} {rs : List Request}
    (h : Shape k rank C p rs) : StockBucketRosterProof.Roster rank C p rs := by
  induction h with
  | ready t _ => exact .ready t
  | hole r hi => exact .hole r hi
  | notT a _ _ ih => exact .notT a ih
  | notF a _ _ ih => exact .notF a ih
  | andT a b _ _ ih => exact .andT a b ih
  | andF a b _ _ _ il ir => exact .andF a b il ir
  | allT s a w _ _ _ ih => exact .allT s a w ih
  | fresh s a n _ _ _ ih => exact .fresh s a n ih

/-- Append formulation: does not consume even one later foreign receipt.
The two AndF branches consume *successive* subsequences of ids, even
when their requests and material proofs are textually identical. -/
theorem fillExact {k rank : Nat} {C : Br} {code : Sketch} {rs : List Request}
    (D : List Done) (h : Shape k rank C code rs) :
    ∀ (i : Nat) (suffix : List Job), Picks k D i rs →
    ∃ t, fillPinned D rank C code (jobsFrom i rs ++ suffix) = some (t,suffix) ∧
      t.check k C = true := by
  induction h with
  | ready t hc =>
    intro i suffix _
    exact ⟨t,rfl,hc⟩
  | hole r lower =>
    intro i suffix hc
    rcases hc.2.1 with ⟨t,live,checked⟩
    refine ⟨t,?_,(Bool.and_eq_true_iff.mp checked).2⟩
    simp [jobsFrom,fillPinned,live,lower,StockBucketTinyProof.requestSelf]
  | notT a ha _ ih =>
    intro i suffix hh
    obtain ⟨t,e,ht⟩ := ih i suffix hh
    exact ⟨.notT a t,by simp [fillPinned,e],by simp [Tree.check,ha,ht]⟩
  | notF a ha _ ih =>
    intro i suffix hh
    obtain ⟨t,e,ht⟩ := ih i suffix hh
    exact ⟨.notF a t,by simp [fillPinned,e],by simp [Tree.check,ha,ht]⟩
  | andT a b ha _ ih =>
    intro i suffix hh
    obtain ⟨t,e,ht⟩ := ih i suffix hh
    exact ⟨.andT a b t,by simp [fillPinned,e],by simp [Tree.check,ha,ht]⟩
  | @andF C p q rs ts a b ha _ _ il ir =>
    intro i suffix hh
    obtain ⟨hl,hr⟩ := (picksAppend k D rs ts i).mp hh
    obtain ⟨l,el,cl⟩ := il i (jobsFrom (past i rs) ts ++ suffix) hl
    obtain ⟨r,er,cr⟩ := ir (past i rs) suffix hr
    refine ⟨.andF a b l r,?_,by simp [Tree.check,ha,cl,cr]⟩
    simp [jobsAppend,List.append_assoc,fillPinned,el,er]
  | allT s a w ha hw _ ih =>
    intro i suffix hh
    obtain ⟨t,e,ht⟩ := ih i suffix hh
    exact ⟨.allT s a w t,by simp [fillPinned,e],by simp [Tree.check,ha,hw.check,ht]⟩
  | fresh s a n ha hn _ ih =>
    intro i suffix hh
    obtain ⟨t,e,ht⟩ := ih i suffix hh
    exact ⟨.fresh s a n t,by simp [fillPinned,e],by simp [Tree.check,ha,hn,ht]⟩

theorem requestsTyped {k rank : Nat} {C : Br} {p : Sketch}
    {rs : List Request} {i : Nat} {D : List Done}
    (shape : Shape k rank C p rs) (picked : Picks k D i rs) :
    ∀ r ∈ rs, TypedRequest k r ∧ r.sort.level < rank := by
  intro r rm
  exact ⟨picksTyped picked r rm,StockBucketRosterProof.lowerOfRoster (shapeRoster shape) r rm⟩

theorem installed {k rank : Nat} {A B : Agenda} {C : Br} {p : Sketch}
    {rs : List Request} {ids suffix : List Job} {D : List Done}
    (shape : Shape k rank C p rs) (wellC : well k C = true)
    (allocated : allocAll A rs = some (B,ids)) (picked : Picks k D A.next rs) :
    collect rank C p = some rs ∧
      ∃ t, fillPinned D rank C p (ids ++ suffix) = some (t,suffix) ∧ t.audit k C = true := by
  obtain ⟨t,eq,ck⟩ := fillExact D shape A.next suffix picked
  refine ⟨StockBucketRosterProof.collectOfRoster (shapeRoster shape),t,?_,?_⟩
  · rw [(allocAllPinned allocated).2]
    exact eq
  · simp [Tree.audit,wellC,ck]

/-- One full actual ascending solver row. Installation is possible only
after the lower rows needed by this exact allocated cell are in D. -/
theorem solvePreparedHigher {k rank : Nat} {A B : Agenda} {j : Job}
    {p : Sketch} {rs : List Request} {ids : List Job} {D : List Done}
    (rankTag : j.request.sort.level = rank) (nonzero : rank ≠ 0)
    (unused : lookup j.id D = none)
    (shape : Shape k rank j.request.roof p rs) (roof : well k j.request.roof = true)
    (allocation : allocAll A rs = some (B,ids)) (picked : Picks k D A.next rs) :
    ∃ t, solveOne k rank D ⟨j,.higher p,ids⟩ = some (⟨j,t⟩::D) ∧
      t.audit k j.request.roof = true := by
  obtain ⟨_,t,ret,checked⟩ := installed (suffix := []) shape roof allocation picked
  have er : fillPinned D rank j.request.roof p ids = some (t,[]) := by
    simpa only [List.append_nil] using ret
  exact ⟨t,by simp [solveOne,rankTag,nonzero,unused,er,checked],checked⟩

theorem equalHeaderTwice (r : Request) (i : Nat) :
    jobsFrom i [r,r] = [⟨i,r⟩,⟨i+1,r⟩] := rfl

end StockBucketOrderedFill
