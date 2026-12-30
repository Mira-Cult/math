import NativeSemanticRank
namespace NativeLazyReceipt.Semantic
set_option maxHeartbeats 2000000

/-- Only pure ordinal arithmetic is supplied to this theorem. The
    intended advance is γ + ω^α. The active limit law is precisely
    continuity and cofinality of finite sums of lower powers. -/
structure ExpOrdinalLaws {α : Type} (O : Scale α) where
  advance : α → α → α
  advance_gt : ∀ γ a, O.lt γ (advance γ a)
  zero_gap : ∀ γ k, O.lt k (advance γ O.zero) → O.le k γ
  limit : ∀ γ a (β d : Nat → α), a ≠ O.zero →
    (∀ i, O.lt (β i) a) →
    (∀ b, O.lt b a → ∀ start, ∃ i, start≤i ∧ β i=b) →
    d 0 = γ → (∀ i, d (i+1)=advance (d i) (β i)) →
    (∀ i, O.lt (d i) (advance γ a)) ∧
      (∀ k, O.lt k (advance γ a) → ∃ i, O.le k (d i))

theorem Scale.le_lt {α : Type} (O : Scale α) {a b c : α}
    (h : O.le a b) (e : O.lt b c) : O.lt a c := by
  cases h with
  | inl h => exact O.trans h e
  | inr h => exact h ▸ e

structure RankedBoard {α : Type} (O : Scale α) (cap : α) where
  M : Carrier
  good : Good M
  rank : Actor → α
  exactRank : RankSpec O M rank
  bound : ∀ q, O.le (rank q) cap
  coverage : ∀ k, O.le k cap → Attained M rank k
  reserve : NTerm
  reserved : Reserve M reserve

/-- The source stream enumerates actual native successors, each
    infinitely often. It is not enumerated by supplying ranks. -/
structure RankedSource {α : Type} (O : Scale α) where
  M : Carrier
  good : Good M
  rank : Actor → α
  exactRank : RankSpec O M rank
  child : ∀ q, M (actorRoot q) → Nat → Actor
  child_step : ∀ q h i, Step M (child q h i) q
  child_fair : ∀ q h p, Step M p q → ∀ start, ∃ i, start≤i ∧ child q h i=p

/-- Literal semantic chart formation relation. No ordinal label or
    rank arithmetic occurs in these constructor clauses. -/
inductive ExpBuilt (A : Carrier) : Actor → Carrier → NTerm →
    Carrier → NTerm → NTerm → Prop where
  | inactive {q C t} : ¬ A (actorRoot q) →
      ExpBuilt A q C t (Lift C (.pair t .leaf)) (selected t) (spare t)
  | active {q C t} (kids : Nat → Actor) (Ms : Nat → Carrier)
      (ts ss : Nat → NTerm) :
      A (actorRoot q) →
      (∀ i, Step A (kids i) q) →
      (∀ p, Step A p q → ∀ start, ∃ i, start≤i ∧ kids i=p) →
      Ms 0 = C → ts 0 = t →
      (∀ i, ExpBuilt A (kids i) (Ms i) (ts i) (Ms (i+1)) (ts (i+1)) (ss i)) →
      ExpBuilt A q C t (Lift (Union Ms) (.pair (ss 0) .leaf))
        (selected (ss 0)) (spare (ss 0))

structure ExpResult {α : Type} {O : Scale α} (A : RankedSource O) (q : Actor)
    {γ : α} (B : RankedBoard O γ) (cap : α) where
  board : RankedBoard O cap
  spareReserve : NTerm
  spare_reserved : Reserve board.M spareReserve
  growth : leaves B.reserve < leaves spareReserve ∧ leaves spareReserve < leaves board.reserve
  extension : Extension B.M board.M
  stable : ∀ p, B.M (actorRoot p) → board.rank p = B.rank p
  small : SmallStable B.M board.M B.reserve
  built : ExpBuilt A.M q B.M B.reserve board.M board.reserve spareReserve

noncomputable def raisedBoard {α : Type} {O : Scale α} {γ top : α}
    (B : RankedBoard O γ)
    (bound : ∀ q, O.lt (B.rank q) top)
    (cover : CoveredBelow O B.M B.rank top) (topne : top≠O.zero) :
    RankedBoard O top :=
  { M := Lift B.M (.pair B.reserve .leaf)
    good := Good.lift B.good B.reserved.2.1 B.reserved.1
    rank := liftRank B.rank B.reserve top
    exactRank := RankSpec.lift B.good B.exactRank B.reserved.2.1 B.reserved.1 topne bound cover
    bound := liftRank_bound bound
    coverage := liftRank_coverage B.good B.reserved.1 B.reserved.2.1 cover
    reserve := selected B.reserve
    reserved := reserve_selected B.good B.reserved }

theorem Exp.exists {α : Type} {O : Scale α} (L : ExpOrdinalLaws O) (A : RankedSource O) :
    ∀ (q : Actor) (γ : α) (B : RankedBoard O γ),
      Nonempty (ExpResult A q B (L.advance γ (A.rank q))) := by
  classical
  intro q
  induction q using A.good.wf.induction with
  | h q ih =>
    intro γ B
    by_cases act : A.M (actorRoot q)
    · let kids := A.child q act
      let β : Nat → α := fun i => A.rank (kids i)
      let caps : Nat → α := Nat.rec γ (fun i c => L.advance c (β i))
      let run : (i : Nat) → RankedBoard O (caps i) :=
        Nat.rec (motive:=fun i => RankedBoard O (caps i)) B
          (fun i b => (Classical.choice (ih (kids i) (A.child_step q act i) (caps i) b)).board)
      let returns : (i : Nat) → ExpResult A (kids i) (run i) (caps (i+1)) :=
        fun i => Classical.choice (ih (kids i) (A.child_step q act i) (caps i) (run i))
      have next (i : Nat) : run (i+1) = (returns i).board := rfl
      let Ms : Nat → Carrier := fun i => (run i).M
      let rs : Nat → Actor → α := fun i => (run i).rank
      let ts : Nat → NTerm := fun i => (run i).reserve
      let ss : Nat → NTerm := fun i => (returns i).spareReserve
      have chain : Chain Ms := fun i => by
        change Extension (run i).M (run (i+1)).M
        rw [next i]
        exact (returns i).extension
      have rankchain : RankChain Ms rs := fun i p hp => by
        change (run (i+1)).rank p = (run i).rank p
        rw [next i]
        exact (returns i).stable p hp
      have small : ∀ i, SmallStable (Ms i) (Ms (i+1)) (ts i) := fun i => by
        change SmallStable (run i).M (run (i+1)).M (run i).reserve
        rw [next i]
        exact (returns i).small
      have growth : ∀ i, leaves (ts i) < leaves (ts (i+1)) := fun i => by
        change leaves (run i).reserve < leaves (run (i+1)).reserve
        rw [next i]
        exact Nat.lt_trans (returns i).growth.1 (returns i).growth.2
      have nz : A.rank q ≠ O.zero := fun e => ((A.exactRank.inactive q).mpr e) act
      have beta_lt (i : Nat) : O.lt (β i) (A.rank q) :=
        A.exactRank.strict _ _ (A.child_step q act i)
      have beta_fair (b : α) (hb : O.lt b (A.rank q)) (start : Nat) :
          ∃ i, start≤i ∧ β i=b := by
        obtain ⟨p,hp,he⟩ := A.exactRank.allLower q b hb
        obtain ⟨i,hi,ei⟩ := A.child_fair q act p hp start
        exact ⟨i,hi,(congrArg A.rank ei).trans he⟩
      have caplimit := L.limit γ (A.rank q) β caps nz beta_lt beta_fair rfl (fun _ => rfl)
      let top := L.advance γ (A.rank q)
      have Gs : ∀ i, Good (Ms i) := fun i => (run i).good
      have Rs : ∀ i, RankSpec O (Ms i) (rs i) := fun i => (run i).exactRank
      have Gun := Good.direct_union chain Gs Rs rankchain
      let unrank := directUnionRank O Ms rs
      have Run : RankSpec O (Union Ms) unrank := RankSpec.direct_union chain Gs Rs rankchain
      have zlt : O.lt O.zero top := by
        rcases O.trichotomy O.zero top with h|h|h
        · exact h
        · have e := caplimit.1 0
          change O.lt (caps 0) top at e
          rw [← h] at e
          exact False.elim (O.zero_min _ e)
        · exact False.elim (O.zero_min _ h)
      have unbound : ∀ p, O.lt (unrank p) top :=
        directUnionRank_bound chain rankchain (fun i p =>
          O.le_lt ((run i).bound p) (caplimit.1 i)) zlt
      have positive : ∃ n p, Ms n (actorRoot p) := by
        obtain ⟨p,ha,hb,he⟩ := (run 1).coverage (caps 1) (Or.inr rfl)
        have nz1 : caps 1 ≠ O.zero := by
          intro e
          have h := L.advance_gt γ (β 0)
          change O.lt γ (caps 1) at h
          rw [e] at h
          exact O.zero_min _ h
        by_cases hx : Ms 1 (actorRoot p)
        · exact ⟨1,p,hx⟩
        · exact False.elim (nz1 (he.symm.trans (((Rs 1).inactive p).mp hx)))
      have uncover : CoveredBelow O (Union Ms) unrank top :=
        directUnionRank_cover chain Gs rankchain Rs
          (fun k hk => by obtain ⟨i,hi⟩ := caplimit.2 k hk; exact ⟨i,(run i).coverage k hi⟩)
          positive
      let frozen := ss 0
      have fRes1 : Reserve (Ms 1) frozen := by
        exact (returns 0).spare_reserved
      have fslt : leaves frozen < leaves (ts 1) := by
        exact (returns 0).growth.2
      have fstsmall := direct_union_small chain small growth 1
      have frozenRes : Reserve (Union Ms) frozen :=
        ⟨⟨1,fRes1.1⟩,fun h => fRes1.2.1 ((fstsmall (.pair frozen .leaf) (by simp [leaves]; omega)).mp h),
          fRes1.2.2⟩
      let out : RankedBoard O top :=
        { M := Lift (Union Ms) (.pair frozen .leaf)
          good := Good.lift Gun frozenRes.2.1 frozenRes.1
          rank := liftRank unrank frozen top
          exactRank := RankSpec.lift Gun Run frozenRes.2.1 frozenRes.1
            (fun h => O.zero_min _ (h ▸ zlt)) unbound uncover
          bound := liftRank_bound unbound
          coverage := liftRank_coverage Gun frozenRes.1 frozenRes.2.1 uncover
          reserve := selected frozen
          reserved := reserve_selected Gun frozenRes }
      have frgt : leaves B.reserve < leaves frozen := (returns 0).growth.1
      refine ⟨{
        board := out
        spareReserve := spare frozen
        spare_reserved := reserve_spare Gun frozenRes
        growth := ⟨Nat.lt_trans frgt (selected_growth frozen frozenRes.2.2).1,
          (selected_growth frozen frozenRes.2.2).2⟩
        extension := (Extension.into_union chain Gs 0).trans (Extension.safe_lift Gun frozenRes.2.1)
        stable := ?_
        small := (direct_union_small chain small growth 0).trans (safe_small frozen) (Nat.le_of_lt frgt)
        built := ?_ }⟩
      · intro p hp
        change liftRank unrank frozen top p = B.rank p
        rw [liftRank_stable Gun frozenRes.2.1 p (show Union Ms (actorRoot p) from ⟨0,hp⟩)]
        exact directUnionRank_active chain rankchain (n:=0) hp
      · apply ExpBuilt.active kids Ms ts ss act (A.child_step q act) (A.child_fair q act) rfl rfl
        intro i
        change ExpBuilt A.M (kids i) (run i).M (run i).reserve (run (i+1)).M (run (i+1)).reserve (returns i).spareReserve
        rw [next i]
        exact (returns i).built
    · have az := (A.exactRank.inactive q).mp act
      rw [az]
      let top := L.advance γ O.zero
      have bound : ∀ p, O.lt (B.rank p) top := fun p =>
        O.le_lt (B.bound p) (L.advance_gt γ O.zero)
      have cover : CoveredBelow O B.M B.rank top := fun k hk => B.coverage k (L.zero_gap γ k hk)
      have topne : top ≠ O.zero := fun e => O.zero_min γ (e ▸ L.advance_gt γ O.zero)
      let out := raisedBoard B bound cover topne
      exact ⟨{
        board := out
        spareReserve := spare B.reserve
        spare_reserved := reserve_spare B.good B.reserved
        growth := selected_growth B.reserve B.reserved.2.2
        extension := Extension.safe_lift B.good B.reserved.2.1
        stable := fun p hp => liftRank_stable B.good B.reserved.2.1 p hp
        small := safe_small B.reserve
        built := ExpBuilt.inactive act }⟩


/-- A concrete diagonal enumeration, also useful for certified
    fair streams which do not select by rank. -/
def diagPair : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let p := diagPair n
    if p.2 = 0 then (0,p.1+1) else (p.1+1,p.2-1)

def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + (n+1)

theorem diagPair_sum (n : Nat) : (diagPair n).1 + (diagPair n).2 ≤ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [diagPair]
    split
    · omega
    · omega

theorem diagPair_offset (n k : Nat) (h : diagPair n = (0,k)) :
    ∀ a, a≤k → diagPair (n+a) = (a,k-a) := by
  intro a
  induction a with
  | zero => simpa using h
  | succ a ih =>
    intro ha
    have e := ih (by omega)
    rw [Nat.add_succ,diagPair,e]
    simp
    have hne : k-a ≠ 0 := by omega
    rw [ite_eq_right hne]
    congr 1

theorem diagPair_triangle (k : Nat) : diagPair (triangle k) = (0,k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [triangle,Nat.add_succ,diagPair,diagPair_offset (triangle k) k ih k (by omega)]
    simp

theorem diagPair_surj (a b : Nat) : ∃ n, diagPair n = (a,b) := by
  refine ⟨triangle (a+b)+a,?_⟩
  rw [diagPair_offset _ _ (diagPair_triangle (a+b)) a (by omega)]
  congr 1
  omega

def decodeTerm : Nat → NTerm
  | 0 => .leaf
  | n+1 => .pair (decodeTerm (diagPair n).1) (decodeTerm (diagPair n).2)
termination_by n => n
decreasing_by
  · have h := diagPair_sum n; omega
  · have h := diagPair_sum n; omega

theorem decodeTerm_surj (t : NTerm) : ∃ n, decodeTerm n = t := by
  induction t with
  | leaf => exact ⟨0,by rw [decodeTerm]⟩
  | pair a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    obtain ⟨n,hn⟩ := diagPair_surj i j
    refine ⟨n+1,?_⟩
    rw [decodeTerm,hn]
    simp [hi,hj]

def decodeActor (n : Nat) : Actor := (decodeTerm (diagPair n).1,decodeTerm (diagPair n).2)
def fairActor (i : Nat) : Actor := decodeActor (diagPair i).1

theorem decodeActor_surj (q : Actor) : ∃ n, decodeActor n=q := by
  obtain ⟨a,ha⟩ := decodeTerm_surj q.1
  obtain ⟨b,hb⟩ := decodeTerm_surj q.2
  obtain ⟨n,hn⟩ := diagPair_surj a b
  refine ⟨n,?_⟩
  unfold decodeActor
  rw [hn]
  exact Prod.ext ha hb

theorem fairActor_fair (q : Actor) (start : Nat) : ∃ i, start≤i ∧ fairActor i=q := by
  obtain ⟨n,hn⟩ := decodeActor_surj q
  obtain ⟨i,hi⟩ := diagPair_surj n start
  refine ⟨i,?_,?_⟩
  · have e := diagPair_sum i
    rw [hi] at e
    simp at e
    omega
  · unfold fairActor
    rw [hi]
    exact hn

noncomputable def fairOperand (M : Carrier) (i : Nat) : Actor := by
  classical
  exact if M (fairActor i).1 ∧ M (fairActor i).2 then fairActor i else (.leaf,.leaf)

theorem fairOperand_member {M : Carrier} (G : Good M) (i : Nat) :
    M (fairOperand M i).1 ∧ M (fairOperand M i).2 := by
  unfold fairOperand
  split
  · assumption
  · exact ⟨G.leaf,G.leaf⟩

theorem fairOperand_fair {M : Carrier} (q : Actor) (ha : M q.1) (hb : M q.2) (start : Nat) :
    ∃ i, start≤i ∧ fairOperand M i=q := by
  obtain ⟨i,hi,eq⟩ := fairActor_fair q start
  refine ⟨i,hi,?_⟩
  unfold fairOperand
  rw [eq,ite_eq_left ⟨ha,hb⟩]

noncomputable def canonicalChild {M : Carrier} (G : Good M)
    (q : Actor) (i : Nat) : Actor :=
  let h := fairOperand_member G i
  (Classical.choose (F.total G.down G.wf q (fairOperand M i).1 h.1),
   Classical.choose (F.total G.down G.wf q (fairOperand M i).2 h.2))

theorem canonicalChild_step {M : Carrier} (G : Good M) (q : Actor) (ha : M (actorRoot q))
    (i : Nat) : Step M (canonicalChild G q i) q := by
  let h := fairOperand_member G i
  exact ⟨ha,(fairOperand M i).1,(fairOperand M i).2,h.1,h.2,
    (Classical.choose_spec (F.total G.down G.wf q (fairOperand M i).1 h.1)).1,
    (Classical.choose_spec (F.total G.down G.wf q (fairOperand M i).2 h.2)).1⟩

theorem canonicalChild_fair {M : Carrier} (G : Good M) (q p : Actor)
    (hp : Step M p q) (start : Nat) : ∃ i, start≤i ∧ canonicalChild G q i=p := by
  obtain ⟨ha,x,y,hx,hy,fx,fy⟩ := hp
  obtain ⟨i,hi,eq⟩ := fairOperand_fair (x,y) hx hy start
  have h := fairOperand_member G i
  have f1 := (Classical.choose_spec (F.total G.down G.wf q (fairOperand M i).1 h.1)).1
  have f2 := (Classical.choose_spec (F.total G.down G.wf q (fairOperand M i).2 h.2)).1
  have e1 : (fairOperand M i).1=x := congrArg Prod.fst eq
  have e2 : (fairOperand M i).2=y := congrArg Prod.snd eq
  change F M q.1 q.2 (fairOperand M i).1 (canonicalChild G q i).1 at f1
  change F M q.1 q.2 (fairOperand M i).2 (canonicalChild G q i).2 at f2
  rw [e1] at f1
  rw [e2] at f2
  exact ⟨i,hi,Prod.ext (F.det f1 fx) (F.det f2 fy)⟩

noncomputable def RankedSource.canonical {α : Type} {O : Scale α} {M : Carrier}
    (G : Good M) (r : Actor → α) (R : RankSpec O M r) : RankedSource O :=
  { M := M
    good := G
    rank := r
    exactRank := R
    child := fun q _ => canonicalChild G q
    child_step := fun q h i => canonicalChild_step G q h i
    child_fair := fun q _ p h n => canonicalChild_fair G q p h n }

end NativeLazyReceipt.Semantic

#print axioms NativeLazyReceipt.Semantic.Exp.exists
#print axioms NativeLazyReceipt.Semantic.decodeTerm_surj
#print axioms NativeLazyReceipt.Semantic.fairActor_fair
#print axioms NativeLazyReceipt.Semantic.canonicalChild_step
#print axioms NativeLazyReceipt.Semantic.canonicalChild_fair

