import OrdinalAnalysisMathlib.FiniteHereditaryUnionRank
import OrdinalAnalysis.FiniteConflict

/-! Apply the hereditary-union theorem to the actual tree of still
unsettled finite conflict histories. Histories are stored newest first. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysis.FiniteConflict

open FiniteHereditaryUnionRank

def pathLive (R : Relation) : List Nat → Prop
  | [] => True
  | [_] => True
  | a::b::rest => R a b ∧ pathLive R (b::rest)

def prefixStep (a b : List Nat) : Prop :=
  ∃ x, a=x::b

theorem live_parent (R : Relation) {a b : List Nat} (h : prefixStep a b)
    (hl : pathLive R a) : pathLive R b := by
  obtain ⟨x,rfl⟩ := h
  cases b with
  | nil => trivial
  | cons y rest => exact hl.2

theorem pathLive_intersection (R : Nat → Relation) (H : List Nat) (xs : List Nat) :
    pathLive (intersection R H) xs ↔ ∀ e,e∈H → pathLive (R e) xs := by
  induction xs with
  | nil => simp [pathLive]
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathLive]
    | cons b rest =>
      change ((∀ e,e∈H → R e a b) ∧ pathLive (intersection R H) (b::rest)) ↔ _
      rw [ih]
      constructor
      · rintro ⟨h1,h2⟩ e he
        exact ⟨h1 e he,h2 e he⟩
      · intro h
        exact ⟨fun e he => (h e he).1,fun e he => (h e he).2⟩

theorem pathWF (R : Relation) (wf : WellFounded R) :
    WellFounded (fun a b : List Nat => prefixStep a b ∧ pathLive R a) := by
  have nonemptyAcc : ∀ b, Acc R b → ∀ rest,
      Acc (fun a b : List Nat => prefixStep a b ∧ pathLive R a) (b::rest) := by
    intro b acc
    induction acc with
    | intro b _ ih =>
      intro rest
      constructor
      rintro _ ⟨⟨a,rfl⟩,hl⟩
      exact ih a hl.1 (b::rest)
  constructor
  intro xs
  cases xs with
  | nil =>
    constructor
    rintro _ ⟨⟨a,rfl⟩,_⟩
    exact nonemptyAcc a (wf.apply a) []
  | cons a rest => exact nonemptyAcc a (wf.apply a) rest

noncomputable def pathRank (R : Relation) (wf : WellFounded R) (xs : List Nat) :
    Ordinal.{0} :=
  @WellFounded.rank (List Nat) (fun a b => prefixStep a b ∧ pathLive R a) (pathWF R wf) xs

/-- The descent-tree rank above any live history is exactly the rank
of its most recently read value in the original relation. -/
theorem pathRank_live (R : Relation) (wf : WellFounded R) (a : Nat) (rest : List Nat)
    (hl : pathLive R (a::rest)) :
    pathRank R wf (a::rest) = @WellFounded.rank Nat R wf a := by
  induction a using wf.induction generalizing rest with
  | h a ih =>
    rw [pathRank]
    rw [@WellFounded.rank_eq (List Nat) (fun a b => prefixStep a b ∧ pathLive R a)
      (pathWF R wf) (a::rest), @WellFounded.rank_eq Nat R wf a]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro b
      obtain ⟨bs,⟨⟨v,eq⟩,hv⟩⟩ := b
      subst bs
      change Order.succ (pathRank R wf (v::a::rest)) ≤ _
      rw [ih v hv.1 (a::rest) hv]
      exact Ordinal.le_iSup _ (⟨v,hv.1⟩ : {x // R x a})
    · apply Ordinal.iSup_le
      intro b
      have hp : pathLive R (b.val::a::rest) := ⟨b.property,hl⟩
      have step : prefixStep (b.val::a::rest) (a::rest) ∧ pathLive R (b.val::a::rest) :=
        ⟨⟨b.val,rfl⟩,hp⟩
      have h := Ordinal.le_iSup
        (fun q : {x : List Nat // prefixStep x (a::rest) ∧ pathLive R x} =>
          Order.succ (pathRank R wf q.val)) ⟨b.val::a::rest,step⟩
      rw [ih b.val b.property (a::rest) hp] at h
      exact h

theorem pathRank_dead (R : Relation) (wf : WellFounded R) (xs : List Nat)
    (dead : ¬ pathLive R xs) : pathRank R wf xs = 0 := by
  unfold pathRank
  rw [WellFounded.rank_eq]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro b
    exact False.elim (dead (live_parent R b.property.1 b.property.2))
  · exact bot_le

theorem pathRank_root (R : Relation) (wf : WellFounded R) :
    pathRank R wf [] = ⨆ a : Nat, Order.succ (@WellFounded.rank Nat R wf a) := by
  unfold pathRank
  rw [WellFounded.rank_eq]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro b
    obtain ⟨bs,⟨⟨a,eq⟩,ha⟩⟩ := b
    subst bs
    change Order.succ (pathRank R wf [a]) ≤ _
    rw [pathRank_live R wf a [] ha]
    exact Ordinal.le_iSup _ a
  · apply Ordinal.iSup_le
    intro a
    have h := Ordinal.le_iSup
      (fun q : {x : List Nat // prefixStep x [] ∧ pathLive R x} =>
        Order.succ (pathRank R wf q.val)) ⟨[a],⟨⟨a,rfl⟩,True.intro⟩⟩
    rw [pathRank_live R wf a [] True.intro] at h
    exact h

def completed (edges : List (List Nat)) (R : Nat → Relation) (xs : List Nat) : Prop :=
  ∃ edge, edge∈edges ∧ ∀ e,e∈edge → ¬ pathLive (R e) xs

def liveHit (edges : List (List Nat)) (R : Nat → Relation)
    (i : Fin (hittingLists edges).length) (xs : List Nat) : Prop :=
  pathLive (intersection R ((hittingLists edges).get i)) xs

theorem unsettled_iff_liveHit (edges : List (List Nat)) (R : Nat → Relation)
    (xs : List Nat) :
    (¬ completed edges R xs) ↔ ∃ i, liveHit edges R i xs := by
  classical
  constructor
  · intro no
    let p : Nat → Bool := fun e => decide (pathLive (R e) xs)
    let H := (roster edges).filter p
    have hit : Hitting edges H := by
      intro edge he
      by_contra miss
      apply no
      refine ⟨edge,he,?_⟩
      intro e hee hl
      exact miss ⟨e,hee,List.mem_filter.mpr
        ⟨List.mem_flatten.mpr ⟨edge,he,hee⟩,by simp [p,hl]⟩⟩
    have hm : H∈hittingLists edges :=
      List.mem_filter.mpr ⟨filter_mem_sublists p _,(hittingExact edges H).mpr hit⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    refine ⟨i,?_⟩
    unfold liveHit
    rw [hi,pathLive_intersection]
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  · rintro ⟨i,hi⟩ ⟨A,hA,failed⟩
    have hit : Hitting edges ((hittingLists edges).get i) :=
      (hittingExact _ _).mp (List.mem_filter.mp ((hittingLists edges).get_mem i)).2
    obtain ⟨e,he,hH⟩ := hit A hA
    exact failed e he ((pathLive_intersection _ _ _).mp hi e hH)

theorem liveHitHereditary (edges : List (List Nat)) (R : Nat → Relation)
    (i : Fin (hittingLists edges).length) (a b : List Nat) :
    prefixStep a b → liveHit edges R i a → liveHit edges R i b :=
  live_parent _

theorem liveHitWF (edges : List (List Nat)) (R : Nat → Relation)
    (W : Winner edges R) (i : Fin (hittingLists edges).length) :
    WellFounded (component prefixStep (liveHit edges R) i) :=
  pathWF _ ((noDescent_iff_wf _).mp
    ((winner_iff_noDescent _ _).mp W _ ((hittingLists edges).get_mem i)))

/-- Still-unsettled prefix tree and the finite union of actual
hitting-list descent trees are identical as relations. -/
theorem unsettledStep_exact (edges : List (List Nat)) (R : Nat → Relation) :
    (fun a b => prefixStep a b ∧ ¬ completed edges R a) =
      union prefixStep (liveHit edges R) := by
  funext a b
  exact propext (and_congr_right fun _ => unsettled_iff_liveHit edges R a)

/-- Under all-stream validation, the actual unsettled tree has
exact rank equal to the maximum of the constituent descent-tree ranks.
This is not the Kleene--Brouwer order type. -/
theorem unsettledRankExact (edges : List (List Nat)) (R : Nat → Relation)
    (W : Winner edges R) (xs : List Nat) :
    unionRank prefixStep (liveHit edges R) (liveHitHereditary edges R) (liveHitWF edges R W) xs =
      maxRank prefixStep (liveHit edges R) (liveHitWF edges R W) xs :=
  rank_exact _ _ _ _ _

theorem unsettledWF (edges : List (List Nat)) (R : Nat → Relation)
    (W : Winner edges R) :
    WellFounded (fun a b => prefixStep a b ∧ ¬ completed edges R a) := by
  rw [unsettledStep_exact]
  exact unionWF prefixStep _ (liveHitHereditary edges R) (liveHitWF edges R W)


private theorem rankCongr {A : Type} (r s : A → A → Prop) (eq : r=s)
    (wr : WellFounded r) (ws : WellFounded s) (x : A) :
    @WellFounded.rank A r wr x = @WellFounded.rank A s ws x := by
  subst s
  rfl

theorem literalUnsettledRankExact (edges : List (List Nat)) (R : Nat → Relation)
    (W : Winner edges R) (xs : List Nat) :
    @WellFounded.rank _ _ (unsettledWF edges R W) xs =
      maxRank prefixStep (liveHit edges R) (liveHitWF edges R W) xs := by
  exact (rankCongr _ _ (unsettledStep_exact edges R) _
    (unionWF prefixStep _ (liveHitHereditary edges R) (liveHitWF edges R W)) xs).trans
    (unsettledRankExact edges R W xs)

end OrdinalAnalysis.FiniteConflict

#print axioms OrdinalAnalysis.FiniteConflict.unsettledStep_exact
#print axioms OrdinalAnalysis.FiniteConflict.unsettledRankExact

#print axioms OrdinalAnalysis.FiniteConflict.pathRank_live
#print axioms OrdinalAnalysis.FiniteConflict.pathRank_root
#print axioms OrdinalAnalysis.FiniteConflict.literalUnsettledRankExact
