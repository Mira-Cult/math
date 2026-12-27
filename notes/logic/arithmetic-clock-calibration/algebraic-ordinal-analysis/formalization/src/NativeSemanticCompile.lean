import NativeSemanticGameUnion
import NativeSemanticCNFIteration
namespace NativeLazyReceipt.Semantic
set_option maxHeartbeats 2000000

/-- An actual source transition system with an executable fair
    successor stream. All states in the stream are real successors
    at active states. Inactive states have no edges. -/
structure SourceGraph (S : Type) where
  edge : S → S → Prop
  wf : WellFounded edge
  active : S → Bool
  next : S → Nat → S
  step : ∀ q, active q = true → ∀ i, edge (next q i) q
  fair : ∀ q p, edge p q → ∀ start, ∃ i, start≤i ∧ next q i=p
  stop : ∀ q, active q = false → ∀ p, ¬ edge p q

/-- Lower-bound witness: every actual source edge is realizable
    by one actual native actor edge, recursively along the same
    owned continuation. No rank function occurs in this definition. -/
def SourceGraph.Dominates {S : Type} (G : SourceGraph S) (M : Carrier) (q : S) (p : Actor) : Prop :=
  G.wf.fix (C:=fun _ => Actor → Prop) (fun q rec p => ∀ t (h : G.edge t q),
    ∃ u, Step M u p ∧ rec t h u) q p

theorem SourceGraph.dominates_iff {S : Type} (G : SourceGraph S) (M : Carrier) (q : S) (p : Actor) :
    G.Dominates M q p ↔ ∀ t, G.edge t q → ∃ u, Step M u p ∧ G.Dominates M t u := by
  unfold SourceGraph.Dominates
  rw [WellFounded.fix_eq]

theorem SourceGraph.Dominates.transport {S : Type} (G : SourceGraph S)
    {M N : Carrier} {R : Actor → Actor → Prop} (H : Simulation M N R) :
    ∀ q p o, R p o → G.Dominates M q o → G.Dominates N q p := by
  intro q
  induction q using G.wf.induction with
  | h q ih =>
    intro p o hrel hdom
    apply (G.dominates_iff N q p).mpr
    intro t ht
    obtain ⟨s,hs,hd⟩ := (G.dominates_iff M q o).mp hdom t ht
    obtain ⟨u,hu,hr⟩ := H.backward hrel hs
    exact ⟨u,hu,ih t ht u s hr hd⟩

/-- Any ordinary wellordered rank satisfying the source's genuine
    child cofinality is bounded by a decreasing native rank whenever
    the actual game simulation above holds. -/
theorem SourceGraph.Dominates.rank_lower {S α : Type} (G : SourceGraph S)
    {M : Carrier} (O : Scale α) (source : S → α) (native : Actor → α)
    (source_cofinal : ∀ q k, O.lt k (source q) → ∃ t, G.edge t q ∧ O.le k (source t))
    (native_strict : ∀ p q, Step M p q → O.lt (native p) (native q)) :
    ∀ q p, G.Dominates M q p → O.le (source q) (native p) := by
  intro q
  induction q using G.wf.induction with
  | h q ih =>
    intro p hdom
    rcases O.trichotomy (source q) (native p) with e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · obtain ⟨t,ht,he⟩ := source_cofinal q (native p) e
      obtain ⟨u,hu,hd⟩ := (G.dominates_iff M q p).mp hdom t ht
      have h1 := ih t ht u hd
      have h2 := native_strict u p hu
      have h3 := O.le_lt h1 h2
      have h4 := O.le_lt he h3
      exact False.elim (O.irrefl _ h4)

/-- Formation, independent of source or target ordinal labels. -/
inductive CompileBuilt {S : Type} (G : SourceGraph S) :
    S → Carrier → NTerm → Carrier → NTerm → NTerm → Prop where
  | stop {q M t} : G.active q = false →
      CompileBuilt G q M t (Lift M (.pair t .leaf)) (selected t) (spare t)
  | step {q M t} (Ms : Nat→Carrier) (ts ss : Nat→NTerm) :
      G.active q = true → Ms 0=M → ts 0=t →
      (∀ i, CompileBuilt G (G.next q i) (Ms i) (ts i) (Ms (i+1)) (ts (i+1)) (ss i)) →
      CompileBuilt G q M t (Lift (Union Ms) (.pair (ss 0) .leaf))
        (selected (ss 0)) (spare (ss 0))

structure PlainBoard where
  desc : Desc
  reserve : NTerm
  good : Good desc.sem
  reserved : Reserve desc.sem reserve

def Desc.rootActor : Desc → Actor
  | .lift _ t => (t,.leaf)
  | _ => (.leaf,.leaf)

theorem rootActor_lift (D : Desc) (t : NTerm) :
    (Desc.lift D t).rootActor = (t,.leaf) := rfl

structure CompileResult {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard) where
  board : PlainBoard
  spareReserve : NTerm
  spare_reserved : Reserve board.desc.sem spareReserve
  growth : leaves B.reserve < leaves spareReserve ∧ leaves spareReserve < leaves board.reserve
  extension : GameExtension B.desc.sem board.desc.sem
  small : SmallStable B.desc.sem board.desc.sem B.reserve
  built : CompileBuilt G q B.desc.sem B.reserve board.desc.sem board.reserve spareReserve
  topActive : board.desc.sem (actorRoot board.desc.rootActor)
  dominates : G.Dominates board.desc.sem q board.desc.rootActor

theorem compile_lift_sem (D : Desc) (t : NTerm) :
    (Desc.lift D t).sem = Lift D.sem (.pair t .leaf) := rfl

theorem compile_union_sem (ds : Nat→Desc) (ts : Nat→NTerm)
    (C : Chain (fun n => (ds n).sem))
    (sm : ∀ n, SmallStable (ds n).sem (ds (n+1)).sem (ts n))
    (gr : ∀ n, leaves (ts n) < leaves (ts (n+1))) :
    (Desc.union ds).sem = Union (fun n => (ds n).sem) := by
  funext w
  apply propext
  exact (direct_union_decidable_membership C sm gr w).symm

def compile_stop {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard)
    (h : G.active q = false) : CompileResult G q B :=
  { board :=
      { desc := .lift B.desc B.reserve
        reserve := selected B.reserve
        good := Good.lift B.good B.reserved.2.1 B.reserved.1
        reserved := reserve_selected B.good B.reserved }
    spareReserve := spare B.reserve
    spare_reserved := reserve_spare B.good B.reserved
    growth := selected_growth B.reserve B.reserved.2.2
    extension := GameExtension.safe_lift B.good B.reserved.2.1 B.reserved.1
    small := safe_small B.reserve
    built := CompileBuilt.stop h
    topActive := special_member B.good.leaf
    dominates := by
      apply (G.dominates_iff _ _ _).mpr
      intro t ht
      exact False.elim (G.stop q h t ht) }

def compile_step {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard)
    (act : G.active q = true)
    (rec : ∀ t, G.edge t q → ∀ B, CompileResult G t B) : CompileResult G q B :=
  let run : Nat → PlainBoard := Nat.rec B (fun i b => (rec (G.next q i) (G.step q act i) b).board)
  let returns (i : Nat) : CompileResult G (G.next q i) (run i) :=
    rec (G.next q i) (G.step q act i) (run i)
  have next (i : Nat) : run (i+1)=(returns i).board := rfl
  let ds : Nat→Desc := fun i => (run i).desc
  let Ms : Nat→Carrier := fun i => (run i).desc.sem
  let ts : Nat→NTerm := fun i => (run i).reserve
  let ss : Nat→NTerm := fun i => (returns i).spareReserve
  have game : GameChain Ms := fun i => by
    change GameExtension (run i).desc.sem (run (i+1)).desc.sem
    rw [next i]
    exact (returns i).extension
  have chain : Chain Ms := fun i => (game i).1
  have Gs : ∀ i, Good (Ms i) := fun i => (run i).good
  have sm : ∀ i, SmallStable (Ms i) (Ms (i+1)) (ts i) := fun i => by
    change SmallStable (run i).desc.sem (run (i+1)).desc.sem (run i).reserve
    rw [next i]
    exact (returns i).small
  have growth : ∀ i, leaves (ts i) < leaves (ts (i+1)) := fun i => by
    change leaves (run i).reserve < leaves (run (i+1)).reserve
    rw [next i]
    exact Nat.lt_trans (returns i).growth.1 (returns i).growth.2
  let frozen := ss 0
  have fRes1 : Reserve (Ms 1) frozen := (returns 0).spare_reserved
  have fslt : leaves frozen < leaves (ts 1) := (returns 0).growth.2
  have frgt : leaves B.reserve < leaves frozen := (returns 0).growth.1
  have fstsmall := direct_union_small chain sm growth 1
  have frozenRes : Reserve (Union Ms) frozen :=
    ⟨⟨1,fRes1.1⟩,fun h => fRes1.2.1
      ((fstsmall (.pair frozen .leaf) (by simp [leaves]; omega)).mp h),fRes1.2.2⟩
  have Gun := Good.union_rank_free game Gs
  let D := Desc.lift (.union ds) frozen
  have semEq : D.sem = Lift (Union Ms) (.pair frozen .leaf) := by
    change (Desc.lift (.union ds) frozen).sem = _
    rw [compile_lift_sem,compile_union_sem ds ts chain sm growth]
  {
    board :=
      { desc := D
        reserve := selected frozen
        good := by rw [semEq]; exact Good.lift Gun frozenRes.2.1 frozenRes.1
        reserved := by rw [semEq]; exact reserve_selected Gun frozenRes }
    spareReserve := spare frozen
    spare_reserved := by rw [semEq]; exact reserve_spare Gun frozenRes
    growth := ⟨Nat.lt_trans frgt (selected_growth frozen frozenRes.2.2).1,
      (selected_growth frozen frozenRes.2.2).2⟩
    extension := by rw [semEq]; exact (game.union_game Gs 0).trans (GameExtension.safe_lift Gun frozenRes.2.1 frozenRes.1)
    small := by rw [semEq]; exact (direct_union_small chain sm growth 0).trans (safe_small frozen) (Nat.le_of_lt frgt)
    built := by
      change CompileBuilt G q B.desc.sem B.reserve D.sem (selected frozen) (spare frozen)
      rw [semEq]
      apply CompileBuilt.step Ms ts ss act rfl rfl
      intro i
      change CompileBuilt G (G.next q i) (run i).desc.sem (run i).reserve
        (run (i+1)).desc.sem (run (i+1)).reserve (returns i).spareReserve
      rw [next i]
      exact (returns i).built
    topActive := by
      change D.sem (actorRoot D.rootActor)
      rw [semEq]
      exact special_member Gun.leaf
    dominates := by
      change G.Dominates D.sem q D.rootActor
      rw [semEq]
      apply (G.dominates_iff _ _ _).mpr
      intro t ht
      obtain ⟨i,_,ei⟩ := G.fair q t ht 0
      let child := (returns i).board.desc.rootActor
      let r := NTerm.pair frozen .leaf
      let p := actorSection r child
      have hactChild : Ms (i+1) (actorRoot child) := by
        change (run (i+1)).desc.sem (actorRoot child)
        rw [next i]
        exact (returns i).topActive
      have hactUnion : Union Ms (actorRoot child) := ⟨i+1,hactChild⟩
      obtain ⟨h1,h2⟩ := Gun.down child.1 child.2 hactUnion
      have hxa := old_member_lift Gun.down frozenRes.2.1 h1
      have hxb := old_member_lift Gun.down frozenRes.2.1 h2
      have fx := F.special_SH Gun frozenRes.2.1 frozenRes.1 hxa
      have fy := F.special_SH Gun frozenRes.2.1 frozenRes.1 hxb
      rw [project_old Gun.down frozenRes.2.1 h1] at fx
      rw [project_old Gun.down frozenRes.2.1 h2] at fy
      refine ⟨p,⟨special_member Gun.leaf,child.1,child.2,hxa,hxb,fx,fy⟩,?_⟩
      have hd : G.Dominates (Ms (i+1)) t child := by
        change G.Dominates (run (i+1)).desc.sem t child
        rw [next i,← ei]
        exact (returns i).dominates
      obtain ⟨_,R,H⟩ := game.union_game Gs (i+1)
      have domU := SourceGraph.Dominates.transport G H t child child (H.identity child hactChild) hd
      -- The final special row hits the child's exact section.
      let Srel := fun p q : Actor => actorRoot p ≠ r ∧ actorProject r p=q
      have Ssim : Simulation (Union Ms) (Lift (Union Ms) r) Srel := by
        refine ⟨?_,?_,?_⟩
        · intro a ha
          have hxy := Gun.down a.1 a.2 ha
          exact ⟨fun e => by rw [e] at ha; exact frozenRes.2.1 ha,
            Prod.ext (project_old Gun.down frozenRes.2.1 hxy.1)
              (project_old Gun.down frozenRes.2.1 hxy.2)⟩
        · intro u v w hrel hs
          have st := Step.project_regular Gun frozenRes.2.1 frozenRes.1 hrel.1 hs
          rw [hrel.2] at st
          exact ⟨_,st,Step.target_regular frozen hs,rfl⟩
        · intro v w s hrel hs
          rw [← hrel.2] at hs
          obtain ⟨u,hu,eq⟩ := Step.lift_regular Gun frozenRes.2.1 frozenRes.1 v s hrel.1 hs
          exact ⟨u,hu,Step.target_regular frozen hu,eq⟩
      exact SourceGraph.Dominates.transport G Ssim t p child
        ⟨section_pair_ne_r r child.1 child.2,actorProject_section r child⟩ domU }

def compileBody {S : Type} (G : SourceGraph S) (q : S)
    (rec : ∀ t, G.edge t q → ∀ B, CompileResult G t B)
    (B : PlainBoard) : CompileResult G q B :=
  if h : G.active q=true then compile_step G q B h rec
  else compile_stop G q B (by cases h' : G.active q <;> simp_all)

def Compile.compute {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard) : CompileResult G q B :=
  G.wf.fix (fun q rec => compileBody G q rec) q B


/-- Total unbounded enumeration search, compiled with its existence
    proof erased. No classical witness supplies a runtime bound. -/
abbrev SearchState (p : Nat → Bool) := {i : Nat // ∃ j, i≤j ∧ p j=true}

def SearchRel (p : Nat → Bool) (x y : SearchState p) : Prop :=
  x.val=y.val+1 ∧ p y.val=false

theorem search_wf (p : Nat → Bool) : WellFounded (SearchRel p) := by
  have h : ∀ n (s : SearchState p), p (s.val+n)=true → Acc (SearchRel p) s := by
    intro n
    induction n with
    | zero =>
      intro s h
      apply Acc.intro
      intro t ht
      have he : p s.val=true := by simpa using h
      have hf := ht.2
      rw [he] at hf
      cases hf
    | succ n ih =>
      intro s h
      apply Acc.intro
      intro t ht
      apply ih t
      have e : t.val+n=s.val+(n+1) := by have eq := ht.1; omega
      rw [e]
      exact h
  exact ⟨fun s => by
    obtain ⟨j,hj,hp⟩ := s.property
    have e : s.val+(j-s.val)=j := by omega
    exact h _ s (e.symm ▸ hp)⟩

def searchBody (p : Nat → Bool) (s : SearchState p)
    (rec : ∀ t, SearchRel p t s → {i : Nat // p i=true}) : {i : Nat // p i=true} :=
  if h : p s.val=true then ⟨s.val,h⟩
  else
    have hf : p s.val=false := by cases e : p s.val <;> simp_all
    have existsNext : ∃ j,s.val+1≤j ∧ p j=true := by
      obtain ⟨j,hj,hp⟩ := s.property
      have ne : s.val≠j := by intro e; rw [e,hp] at hf; cases hf
      exact ⟨j,by omega,hp⟩
    rec ⟨s.val+1,existsNext⟩ ⟨rfl,hf⟩

def search (p : Nat → Bool) (h : ∃ i,p i=true) : {i : Nat // p i=true} :=
  (search_wf p).fix (searchBody p) ⟨0,by obtain ⟨i,hi⟩ := h; exact ⟨i,by omega,hi⟩⟩

/-- Every decidably terminal, effectively enumerable WF source
    with decidable edge relation has the required fair stream. -/
def SourceGraph.ofDecidable {S : Type} (R : S→S→Prop) [DecidableRel R]
    (wf : WellFounded R) (active : S→Bool)
    (live : ∀ q, active q=true → ∃ p,R p q)
    (stop : ∀ q, active q=false → ∀ p, ¬ R p q)
    (decode : Nat→S) (onto : ∀ s, ∃ n,decode n=s) : SourceGraph S :=
  let offer (i : Nat) := decode (diagPair i).1
  let fallback (q : S) (h : active q=true) : {p : S // R p q} :=
    let witness : ∃ i, decide (R (decode i) q)=true := by
      obtain ⟨p,hp⟩ := live q h
      obtain ⟨i,hi⟩ := onto p
      exact ⟨i,by rw [hi]; exact decide_eq_true hp⟩
    let found := search (fun i => decide (R (decode i) q)) witness
    ⟨decode found.val,of_decide_eq_true found.property⟩
  let next (q : S) (i : Nat) : S :=
    if h : active q=true then
      if R (offer i) q then offer i else (fallback q h).val
    else q
  { edge := R
    wf := wf
    active := active
    next := next
    step := by
      intro q h i
      unfold next
      rw [dite_eq_left h]
      split
      · assumption
      · exact (fallback q h).property
    fair := by
      intro q p hp start
      have ha : active q=true := by
        cases e : active q
        · exact False.elim (stop q e p hp)
        · rfl
      obtain ⟨n,hn⟩ := onto p
      obtain ⟨i,hi⟩ := diagPair_surj n start
      have ilt := diagPair_sum i
      rw [hi] at ilt
      have he : offer i=p := by unfold offer; rw [hi]; exact hn
      exact ⟨i,by simp at ilt; omega,by unfold next; rw [dite_eq_left ha,he,ite_eq_left hp]⟩
    stop := stop }


namespace CompileCanary
open Polynomial

def seed : PlainBoard :=
  { desc := .lift .base .leaf
    reserve := seedRoot
    good := by
      have eq : (Desc.lift .base .leaf).sem = seedM := by
        unfold seedM seedRoot
        rw [compile_lift_sem]
        congr
        funext t; apply propext; simp [Desc.sem,Desc.member,Base]
      rw [eq]
      exact seedBoard.good
    reserved := by
      have eq : (Desc.lift .base .leaf).sem = seedM := by
        unfold seedM seedRoot
        rw [compile_lift_sem]
        congr
        funext t; apply propext; simp [Desc.sem,Desc.member,Base]
      rw [eq]
      exact seedRoot_reserve }

def natGraph : SourceGraph Nat :=
  SourceGraph.ofDecidable (fun a b : Nat => a<b) Nat.lt_wfRel.wf (fun n => decide (n≠0))
    (fun q h => ⟨0,by have h' := of_decide_eq_true h; omega⟩)
    (fun q h p hp => by simp at h; omega)
    id (fun n => ⟨n,rfl⟩)

def compiledOne := Compile.compute natGraph 1 seed

def paidLeaf (B : PlainBoard) : Option (Nat × FTrace) :=
  if h : B.desc.sem .leaf then
    let z := F.computeTrace B.good B.desc.rootActor .leaf h
    some (leaves z.out,z.trace)
  else none

#eval (search (fun n => decide (n=7)) ⟨7,by decide⟩).val
#eval leaves (Compile.compute natGraph 0 seed).board.reserve
#eval leaves compiledOne.board.reserve
#eval paidLeaf compiledOne.board

end CompileCanary
end NativeLazyReceipt.Semantic

#print axioms NativeLazyReceipt.Semantic.SourceGraph.Dominates.rank_lower
#print axioms NativeLazyReceipt.Semantic.Compile.compute
#print axioms NativeLazyReceipt.Semantic.search
#print axioms NativeLazyReceipt.Semantic.SourceGraph.ofDecidable

