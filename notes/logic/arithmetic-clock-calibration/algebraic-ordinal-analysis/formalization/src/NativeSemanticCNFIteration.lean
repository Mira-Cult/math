import NativeSemanticCNF
namespace NativeLazyReceipt.Semantic.Polynomial
set_option maxHeartbeats 2000000

def omegaPow (a : Ord) : Ord :=
  ⟨.mk [a.val],.mk
    (fun x hx => by simp at hx; exact hx.symm ▸ a.property)
    (List.pairwise_singleton _ _)⟩

def ordOne : Ord := omegaPow ordZero

theorem raw_lt_pow (a : CNF) : CLT a (.mk [a]) := by
  apply CNF.rec (motive_1:=fun a => CLT a (.mk [a]))
    (motive_2:=fun l => ∀ x, x∈l → CLT x (.mk [x])) _ _ _ a
  · intro xs ih
    cases xs with
    | nil => exact .intro .nil
    | cons x xs =>
      have hx := ih x (by simp)
      have h : CLT x (.mk (x::xs)) := by
        cases xs with
        | nil => exact hx
        | cons y ys => exact hx.trans (.intro (.cons .nil))
      exact .intro (.rel h)
  · intro x h
    cases h
  · intro x xs hx ih y hy
    rcases List.mem_cons.mp hy with e|e
    · subst y; exact hx
    · exact ih y e

theorem ord_lt_pow (a : Ord) : ordLT a (omegaPow a) := raw_lt_pow a.val

theorem pow_mono {a b : Ord} (h : ordLT a b) : ordLT (omegaPow a) (omegaPow b) :=
  .intro (.rel h)

def omegaTower : Nat → Ord
  | 0 => ordOne
  | n+1 => omegaPow (omegaTower n)

theorem omegaTower_strict (n : Nat) : ordLT (omegaTower n) (omegaTower (n+1)) :=
  ord_lt_pow (omegaTower n)

theorem omegaTower_cofinal (a : Ord) : ∃ n, ordLT a (omegaTower n) := by
  obtain ⟨a,h⟩ := a
  induction h with
  | @mk xs h hs ih =>
    cases xs with
    | nil => exact ⟨0,.intro .nil⟩
    | cons x xs =>
      obtain ⟨n,hn⟩ := ih x (by simp)
      exact ⟨n+1,.intro (.rel hn)⟩

theorem omegaTower_advance (n : Nat) :
    ordAdvanceExec (omegaTower n) (omegaTower n) = omegaTower (n+1) := by
  rw [ordAdvanceExec_eq]
  cases n with
  | zero =>
    apply Subtype.ext
    change CNF.mk (addPowList [ordZero.val] ordOne.val) = CNF.mk [ordOne.val]
    simp [addPowList,cut,show CLT ordZero.val ordOne.val from ord_lt_pow ordZero]
  | succ n =>
    apply Subtype.ext
    change CNF.mk (addPowList [(omegaTower n).val] (omegaTower (n+1)).val) =
      CNF.mk [(omegaTower (n+1)).val]
    simp [addPowList,cut,show CLT (omegaTower n).val (omegaTower (n+1)).val from omegaTower_strict n]

def Base : Carrier := fun t => t=.leaf

theorem baseGood : Good Base := by
  have noact : ∀ q : Actor, ¬ Base (actorRoot q) := by
    intro q h
    unfold Base actorRoot at h
    cases h
  have inactive (a b : NTerm) : ¬ Base (.pair a b) := noact (a,b)
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro a b h
    exact False.elim (inactive a b h)
  · exact ⟨fun q => Acc.intro q (fun p h => False.elim (noact q h.1))⟩
  · intro a b x y u v _ _ _ _ _ _ _ _
    exact inactive u v (by assumption)
  · intro a b x y t u v w p z ha hb hx hy ht fx fy fw fp fz
    have ew := F.det fw (.inactive (inactive x y))
    have ep := F.det fp (.inactive (inactive a b))
    have ez := F.det fz (.inactive (inactive u v))
    subst_vars
    exact .inactive (inactive _ _)

def baseRank (_ : Actor) : Ord := ordZero

theorem baseRankSpec : RankSpec ordScale Base baseRank := by
  refine ⟨?_,?_,?_⟩
  · intro q
    constructor
    · intro _; rfl
    · intro _ h; unfold Base actorRoot at h; cases h
  · intro p q h
    have eq := h.1
    unfold Base actorRoot at eq
    cases eq
  · intro q k h
    exact False.elim (ord_zero_min k h)

theorem baseBound : ∀ q, ordLT (baseRank q) ordOne := fun _ => ord_lt_pow ordZero

theorem baseCover : CoveredBelow ordScale Base baseRank ordOne := by
  intro k hk
  have h := ordAdvance_zero_gap ordZero k hk
  have eq : k=ordZero := by
    rcases h with h|h
    · exact False.elim (ord_zero_min _ h)
    · exact h
  subst k
  exact ⟨(.leaf,.leaf),rfl,rfl,rfl⟩

def seedRoot : NTerm := .pair .leaf .leaf
def seedM : Carrier := Lift Base seedRoot
noncomputable def seedRank : Actor → Ord := liftRank baseRank .leaf ordOne

theorem seedRoot_reserve : Reserve seedM seedRoot := by
  have hi : ¬ Base (.pair .leaf .leaf) := by intro h; cases h
  refine ⟨special_member (M:=Base) (reserve:=.leaf) rfl,?_,by decide⟩
  intro h
  change Base (project seedRoot (.pair seedRoot .leaf)) at h
  have hproj : project seedRoot (.pair seedRoot .leaf) = seedRoot := by simp [seedRoot,project]
  rw [hproj] at h
  exact hi h

noncomputable def seedBoard : RankedBoard ordScale (omegaTower 0) :=
  { M := seedM
    good := Good.lift baseGood (by intro h; cases h) rfl
    rank := seedRank
    exactRank := RankSpec.lift baseGood baseRankSpec (by intro h; cases h) rfl
      (fun e => by have h : ordLT ordZero ordOne := ord_lt_pow ordZero; change ordOne=ordZero at e; rw [e] at h; exact ord_zero_min _ h) baseBound baseCover
    bound := liftRank_bound baseBound
    coverage := liftRank_coverage baseGood rfl (by intro h; cases h) baseCover
    reserve := seedRoot
    reserved := seedRoot_reserve }

noncomputable def chooseTop (n : Nat) (B : RankedBoard ordScale (omegaTower n)) : Actor :=
  Classical.choose (B.coverage _ (Or.inr rfl))

theorem chooseTop_rank (n : Nat) (B : RankedBoard ordScale (omegaTower n)) :
    B.rank (chooseTop n B) = omegaTower n :=
  (Classical.choose_spec (B.coverage _ (Or.inr rfl))).2.2

noncomputable def nextIteration (n : Nat) (B : RankedBoard ordScale (omegaTower n)) :
    ExpResult (RankedSource.canonical B.good B.rank B.exactRank) (chooseTop n B) B
      (omegaTower (n+1)) := by
  have h := cnf_exp_exists (RankedSource.canonical B.good B.rank B.exactRank)
    (chooseTop n B) (omegaTower n) B
  change Nonempty (ExpResult (RankedSource.canonical B.good B.rank B.exactRank)
    (chooseTop n B) B (ordAdvanceExec (omegaTower n) (B.rank (chooseTop n B)))) at h
  rw [chooseTop_rank n B,omegaTower_advance] at h
  exact Classical.choice h

noncomputable def iteration : (n : Nat) → RankedBoard ordScale (omegaTower n) :=
  Nat.rec (motive:=fun n => RankedBoard ordScale (omegaTower n)) seedBoard
    (fun n B => (nextIteration n B).board)

theorem iteration_actual (n : Nat) :
    ExpBuilt (iteration n).M (chooseTop n (iteration n))
      (iteration n).M (iteration n).reserve (iteration (n+1)).M (iteration (n+1)).reserve
      (nextIteration n (iteration n)).spareReserve :=
  (nextIteration n (iteration n)).built

noncomputable def iterM (n : Nat) : Carrier := (iteration n).M
noncomputable def iterR (n : Nat) : Actor → Ord := (iteration n).rank
noncomputable def iterT (n : Nat) : NTerm := (iteration n).reserve

theorem iterChain : Chain iterM := fun n => (nextIteration n (iteration n)).extension
theorem iterRankChain : RankChain iterM iterR := fun n => (nextIteration n (iteration n)).stable
theorem iterSmall : ∀ n, SmallStable (iterM n) (iterM (n+1)) (iterT n) :=
  fun n => (nextIteration n (iteration n)).small
theorem iterGrow : ∀ n, leaves (iterT n) < leaves (iterT (n+1)) := fun n =>
  Nat.lt_trans (nextIteration n (iteration n)).growth.1 (nextIteration n (iteration n)).growth.2

noncomputable def epsilonUnion : Carrier := Union iterM
noncomputable def epsilonUnionRank : Actor → Ord := directUnionRank ordScale iterM iterR

theorem epsilonUnionGood : Good epsilonUnion :=
  Good.direct_union iterChain (fun n => (iteration n).good) (fun n => (iteration n).exactRank) iterRankChain

theorem epsilonUnionExact : RankSpec ordScale epsilonUnion epsilonUnionRank :=
  RankSpec.direct_union iterChain (fun n => (iteration n).good) (fun n => (iteration n).exactRank) iterRankChain

/-- Every hereditary CNF appears below a finite self-Exp stage. -/
theorem epsilonUnionCover (k : Ord) : Attained epsilonUnion epsilonUnionRank k := by
  classical
  by_cases e : k=ordZero
  · subst k
    let q := (NTerm.leaf,NTerm.leaf)
    have ha : seedM (actorRoot q) := special_member (M:=Base) (reserve:=.leaf) rfl
    have hq : epsilonUnion (actorRoot q) := ⟨0,ha⟩
    have hr := directUnionRank_active (O:=ordScale) iterChain iterRankChain (n:=0) ha
    change epsilonUnionRank q = seedRank q at hr
    have hseed : seedRank q = ordOne := by simp [seedRank,liftRank,actorRoot,q]
    rw [hseed] at hr
    obtain ⟨p,hp,he⟩ := epsilonUnionExact.allLower q ordZero (by rw [hr]; exact ord_lt_pow ordZero)
    obtain ⟨_,x,y,hx,hy,fx,fy⟩ := hp
    exact ⟨p,fx.member hx,fy.member hy,he⟩
  · obtain ⟨n,hn⟩ := omegaTower_cofinal k
    exact directUnionRank_attained_pos iterChain iterRankChain (fun n => (iteration n).exactRank) e
      ⟨n,(iteration n).coverage k (Or.inl hn)⟩


def OptionLT {α : Type} (O : Scale α) : Option α → Option α → Prop
  | some a,some b => O.lt a b
  | some _,none => True
  | none,_ => False

theorem option_wf {α : Type} (O : Scale α) : WellFounded (OptionLT O) := by
  have ha : ∀ a : α, Acc (OptionLT O) (some a) := by
    intro a
    induction a using O.wf.induction with
    | h a ih =>
      apply Acc.intro
      intro q hq
      cases q with
      | none => exact False.elim hq
      | some b => exact ih b hq
  apply WellFounded.intro
  intro q
  cases q with
  | some a => exact ha a
  | none =>
    apply Acc.intro
    intro p hp
    cases p with
    | none => exact False.elim hp
    | some a => exact ha a

def topScale {α : Type} (O : Scale α) : Scale (Option α) :=
  { lt := OptionLT O
    wf := option_wf O
    zero := some O.zero
    trans := by
      intro a b c h1 h2
      cases a <;> cases b <;> cases c
      all_goals first | exact False.elim h1 | exact False.elim h2 | exact True.intro | exact O.trans h1 h2
    trichotomy := by
      intro a b
      cases a with
      | none =>
        cases b with
        | none => exact Or.inr (Or.inl rfl)
        | some b => exact Or.inr (Or.inr trivial)
      | some a =>
        cases b with
        | none => exact Or.inl trivial
        | some b =>
          rcases O.trichotomy a b with h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl (congrArg some h))
          · exact Or.inr (Or.inr h)
    zero_min := by
      intro a h
      cases a with
      | none => exact h
      | some a => exact O.zero_min a h }

theorem topRankSpec {α : Type} {O : Scale α} {M : Carrier} {r : Actor → α}
    (R : RankSpec O M r) : RankSpec (topScale O) M (fun q => some (r q)) := by
  refine ⟨?_,?_,?_⟩
  · intro q
    change (¬ M (actorRoot q) ↔ some (r q) = some O.zero)
    rw [Option.some.injEq]
    exact R.inactive q
  · exact fun p q h => R.strict p q h
  · intro q k hk
    cases k with
    | none => exact False.elim hk
    | some k =>
      obtain ⟨p,hp,he⟩ := R.allLower q k hk
      exact ⟨p,hp,congrArg some he⟩

noncomputable def epsilonSpare : NTerm := (nextIteration 0 seedBoard).spareReserve
noncomputable def epsilonRoot : NTerm := .pair epsilonSpare .leaf
noncomputable def epsilonM : Carrier := Lift epsilonUnion epsilonRoot
noncomputable def epsilonActor : Actor := (epsilonSpare,.leaf)

theorem epsilonSpare_reserved : Reserve epsilonUnion epsilonSpare := by
  have h1 : Reserve (iterM 1) epsilonSpare := (nextIteration 0 seedBoard).spare_reserved
  have hlt : leaves epsilonSpare < leaves (iterT 1) := (nextIteration 0 seedBoard).growth.2
  have small := direct_union_small iterChain iterSmall iterGrow 1
  exact ⟨⟨1,h1.1⟩,fun h => h1.2.1 ((small (.pair epsilonSpare .leaf)
    (by simp [leaves]; omega)).mp h),h1.2.2⟩

theorem epsilonGood : Good epsilonM :=
  Good.lift epsilonUnionGood epsilonSpare_reserved.2.1 epsilonSpare_reserved.1

noncomputable def epsilonRank : Actor → Option Ord :=
  liftRank (fun q => some (epsilonUnionRank q)) epsilonSpare none

theorem epsilonRank_exact : RankSpec (topScale ordScale) epsilonM epsilonRank := by
  apply RankSpec.lift epsilonUnionGood (topRankSpec epsilonUnionExact)
    epsilonSpare_reserved.2.1 epsilonSpare_reserved.1
  · intro h; cases h
  · exact fun q => trivial
  · intro k h
    cases k with
    | none => exact False.elim h
    | some k =>
      obtain ⟨q,ha,hb,e⟩ := epsilonUnionCover k
      exact ⟨q,ha,hb,congrArg some e⟩

theorem epsilonRank_top : epsilonRank epsilonActor = none := by
  unfold epsilonRank liftRank epsilonActor actorRoot
  simp

theorem epsilonActor_allLower (a : Ord) :
    ∃ p, Step epsilonM p epsilonActor ∧ epsilonRank p = some a := by
  apply epsilonRank_exact.allLower
  rw [epsilonRank_top]
  trivial

theorem epsilonRank_coverage (a : Option Ord) : Attained epsilonM epsilonRank a := by
  have cover : CoveredBelow (topScale ordScale) epsilonUnion
      (fun q => some (epsilonUnionRank q)) none := by
    intro k h
    cases k with
    | none => exact False.elim h
    | some k =>
      obtain ⟨q,ha,hb,e⟩ := epsilonUnionCover k
      exact ⟨q,ha,hb,congrArg some e⟩
  apply liftRank_coverage epsilonUnionGood epsilonSpare_reserved.1 epsilonSpare_reserved.2.1 cover
  cases a with
  | none => exact Or.inr rfl
  | some a => exact Or.inl trivial

end NativeLazyReceipt.Semantic.Polynomial

#print axioms NativeLazyReceipt.Semantic.Polynomial.omegaTower_cofinal
#print axioms NativeLazyReceipt.Semantic.Polynomial.omegaTower_advance
#print axioms NativeLazyReceipt.Semantic.Polynomial.iteration_actual
#print axioms NativeLazyReceipt.Semantic.Polynomial.epsilonUnionCover
#print axioms NativeLazyReceipt.Semantic.Polynomial.epsilonGood
#print axioms NativeLazyReceipt.Semantic.Polynomial.epsilonRank_exact
#print axioms NativeLazyReceipt.Semantic.Polynomial.epsilonActor_allLower

