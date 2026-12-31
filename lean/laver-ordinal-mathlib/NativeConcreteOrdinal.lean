import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Family
import NativeOrdinalActualSchedule
import NativeCompileGreatestClass

/-! Concrete ordinal interpretation of the native chart compiler.
This optional adapter uses Mathlib's quotient of well-orders. The
intrinsic tree library itself retains its standard-library dependency.
-/

open NativeOrdinalFairSum NativeOrdinalActualSchedule
open NativeLazyReceipt NativeLazyReceipt.Semantic NativeFiniteActorLD
open Ordinal
open scoped Ordinal
open Classical
noncomputable section
namespace NativeConcreteOrdinal

/-- Mathlib ordinal arithmetic, not an assumed semantic interpretation. -/
def ordinalOps : OrdinalOps Ordinal.{0} where
  le := (· ≤ ·)
  lt := (· < ·)
  zero := 0
  add := (· + ·)
  succ := fun a => a + 1
  pow := fun a => ω ^ a
  sup := fun f => ⨆ i, f i
  leRefl := le_refl
  leTrans := le_trans
  leAnti := le_antisymm
  ltLe := le_of_lt
  leLt := lt_of_le_of_lt
  ltLeTrans := lt_of_lt_of_le
  zeroMin := fun _ => zero_le
  succStrict := lt_add_one
  succLeast := fun h => Order.add_one_le_iff.2 h
  addPositive := by
    intro a b h
    simpa using (add_lt_add_iff_left a).2 h
  zeroAdd := zero_add
  addZero := add_zero
  addAssoc := add_assoc
  addMono := add_le_add
  powZero := by simp
  addOne := by intro a; rw [zero_add]
  powPositive := fun a => Ordinal.opow_pos a Ordinal.omega0_pos
  powStrict := fun h => (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h
  powAddClosed := fun {rho a b} ha hb => Ordinal.isPrincipal_add_omega0_opow rho ha hb
  supUpper := fun f i => Ordinal.le_iSup f i
  supLeast := fun h => Ordinal.iSup_le h
  addSup := fun a f => Ordinal.add_iSup a f
  powSup := fun f =>
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).leftOrdContinuous.map_ciSup Ordinal.bddAbove_of_small
  powSuccRepeat := by
    intro a
    change ω ^ (a + 1) = ⨆ n, repeatAdd 0 (· + ·) (ω ^ a) n
    have h (n : Nat) : repeatAdd 0 (· + ·) (ω ^ a) n = (ω ^ a) * (n : Ordinal) := by
      induction n with
      | zero => simp [repeatAdd]
      | succ n ih => simp only [repeatAdd, ih, Nat.cast_succ, mul_add_one]
    simp only [h]
    rw [Ordinal.opow_add_one, Ordinal.iSup_mul_natCast]

theorem absorbOne {a : Ordinal} (ha : 0 < a) : 1 + ω ^ a = ω ^ a := by
  apply Ordinal.add_omega0_opow
  simpa using (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 ha

instance classWellOrder {M : Carrier} (G : Good M) (P : LocalStair G) :
    IsWellOrder (RankClass G P) (classLt G P) where
  trichotomous a b h₁ h₂ := by
    rcases classLTTri G P a b with h | h | h
    · exact False.elim (h₁ h)
    · exact h
    · exact False.elim (h₂ h)
  wf := classWF G P

def chartType {M : Carrier} (G : Good M) (P : LocalStair G) : Ordinal.{0} :=
  Ordinal.type (classLt G P)

def classPosition {M : Carrier} (G : Good M) (P : LocalStair G) (a : RankClass G P) : Ordinal.{0} :=
  Ordinal.typein (classLt G P) a

def toInitialSeg {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (e : InitialEmbedding r s f) : InitialSeg r s where
  toRelEmbedding := ⟨⟨f, e.injective⟩, fun {a b} => e.order a b⟩
  mem_range_of_rel' a b h := e.initial a b h

theorem typeOfGreatest {A : Type} {r : A → A → Prop} [IsWellOrder A r]
    (z : A) (last : ∀ a, r a z ∨ a = z) :
    Ordinal.type r = Ordinal.typein r z + 1 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨a, ha⟩ := Ordinal.typein_surj r h
    rcases last a with hlt | rfl
    · have hlt' := (Ordinal.typein_lt_typein r).2 hlt
      rw [ha] at hlt'
      exact (not_lt_of_ge (le_of_lt (lt_add_one _))) hlt'
    · exact (ne_of_lt (lt_add_one _)) ha
  · exact Order.add_one_le_iff.2 (Ordinal.typein_lt_type r z)

theorem liftType {M : Carrier} (G : Good M) (P : LocalStair G) (r : NTerm)
    (hi : ¬M (Marker r)) (hr : M r) :
    chartType (G.lift hi hr) (localStairLift G P r hi hr) = chartType G P + 1 := by
  let H := G.lift hi hr
  let Q := localStairLift G P r hi hr
  let f := classEmbedding G P H Q (GameExtension.safe_lift G hi hr)
  let z := rankMk H Q (specialPair G r hi hr)
  have h := liftClassSuccessor G P r hi hr
  change InitialEmbedding (classLt G P) (classLt H Q) f ∧
    (∀ x, classLt H Q (f x) z) ∧ (∀ y, y = z ∨ ∃ x, f x = y) at h
  let e : PrincipalSeg (classLt G P) (classLt H Q) :=
    ⟨(toInitialSeg f h.1).toRelEmbedding,z, fun y => by
      constructor
      · rintro ⟨x,rfl⟩
        exact h.2.1 x
      · intro hy
        rcases h.2.2 y with rfl | hh
        · exact False.elim (classLTIrrefl H Q z hy)
        · exact hh⟩
  change chartType H Q = chartType G P + 1
  have last : ∀ y, classLt H Q y z ∨ y = z := fun y => by
    rcases h.2.2 y with eq | ⟨x,eq⟩
    · exact Or.inr eq
    · exact Or.inl (eq ▸ h.2.1 x)
  exact (typeOfGreatest z last).trans (congrArg (· + 1) (Ordinal.typein_top e))

theorem unionType {M : Nat → Carrier} (C : GameChain M) (Gs : ∀ i,Good (M i))
    (Ps : ∀ i,LocalStair (Gs i)) :
    chartType (Good.union_rank_free C Gs) (localStairUnion C Gs Ps) =
      ⨆ i, chartType (Gs i) (Ps i) := by
  let H := Good.union_rank_free C Gs
  let Q := localStairUnion C Gs Ps
  let f := fun i => classEmbedding (Gs i) (Ps i) H Q (C.union_game Gs i)
  have h := unionClassSup C Gs Ps
  change (∀ i, InitialEmbedding (classLt (Gs i) (Ps i)) (classLt H Q) (f i)) ∧
    (∀ y, ∃ i, ∃ x, f i x = y) at h
  let e (i : Nat) := toInitialSeg (f i) (h.1 i)
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨y, hy⟩ := Ordinal.typein_surj (classLt H Q) hlt
    obtain ⟨i,x,rfl⟩ := h.2 y
    have eq : Ordinal.typein (classLt H Q) (f i x) =
        Ordinal.typein (classLt (Gs i) (Ps i)) x := Ordinal.typein_apply (e i) x
    rw [eq] at hy
    have hlt' := Ordinal.typein_lt_type (classLt (Gs i) (Ps i)) x
    rw [hy] at hlt'
    exact (not_lt_of_ge (Ordinal.le_iSup (fun i=>chartType (Gs i) (Ps i)) i)) hlt'
  · exact Ordinal.iSup_le (fun i => (e i).ordinal_type_le)

def valuation : ChartTypeValuation ordinalOps where
  value := chartType
  liftLaw := liftType
  unionLaw := unionType

/-- The source rank is defined by actual well-founded recursion on its
    edge relation, not supplied as a theorem premise. -/
def sourceOrdinalRank {S : Type} (G : SourceGraph S) : S → Ordinal.{0} :=
  G.wf.fix (C := fun _ => Ordinal.{0}) (fun q rec =>
    if a : G.active q = true then ⨆ i, rec (G.next q i) (G.step q a i) + 1 else 0)

theorem sourceOrdinalSpec {S : Type} (G : SourceGraph S) :
    RootRankSpec ordinalOps G (sourceOrdinalRank G) := by
  constructor
  · intro q h
    unfold sourceOrdinalRank
    rw [WellFounded.fix_eq]
    simp [h,ordinalOps]
  · intro q h
    unfold sourceOrdinalRank
    rw [WellFounded.fix_eq]
    simp only [dite_eq_left h]
    rfl

theorem sourceOrdinalLeastUpper {S : Type} (G : SourceGraph S)
    (q : S) (h : G.active q = true) :
    IsLUB (Set.range (fun p : {p : S // G.edge p q} => sourceOrdinalRank G p.val + 1))
      (sourceOrdinalRank G q) := by
  constructor
  · rintro _ ⟨p,rfl⟩
    rw [(sourceOrdinalSpec G).2 q h]
    exact allChildUpper ordinalOps G (sourceOrdinalRank G) q h p.val p.property
  · intro b hb
    rw [(sourceOrdinalSpec G).2 q h]
    exact allChildLeast ordinalOps G (sourceOrdinalRank G) q h b
      (fun p hp => hb ⟨⟨p,hp⟩,rfl⟩)

/-- The final class order has the ordinary ordinal value specified by
the paper. Both the carrier and the source rank are concrete. -/
theorem compileConcreteType {S : Type} (G : SourceGraph S) (q : S)
    (B : PlainBoard) (P : LocalStair B.good) :
    chartType (Compile.compute G q B).board.good (compileLocalStair G q B P) =
       (if G.active q then chartType B.good P + ω ^ sourceOrdinalRank G q
        else chartType B.good P) + 1 :=
  actualCompileType ordinalOps valuation G (sourceOrdinalRank G) (sourceOrdinalSpec G) q B P

theorem compileConcreteGreatestRank {S : Type} (G : SourceGraph S) (q : S)
    (B : PlainBoard) (P : LocalStair B.good) (z : RankClass B.good P)
    (hz : ∀ c, classLt B.good P c z ∨ c = z) :
    classPosition (Compile.compute G q B).board.good (compileLocalStair G q B P)
      (rankMk _ _ (compileRootPair G q B)) =
        classPosition B.good P z + ω ^ sourceOrdinalRank G q := by
  have seed : boardType valuation B P = ordinalOps.succ (classPosition B.good P z) :=
    typeOfGreatest z hz
  have h := actualCompileGreatestType ordinalOps valuation G (sourceOrdinalRank G)
    (sourceOrdinalSpec G) q B P (classPosition B.good P z) seed (fun x h => by change ω ^ (0 : Ordinal) + ω ^ x = ω ^ x; rw [Ordinal.opow_zero]; exact absorbOne h)
  have top := typeOfGreatest (rankMk _ _ (compileRootPair G q B))
    (compileGreatestRank G q B P)
  change chartType (Compile.compute G q B).board.good (compileLocalStair G q B P) =
    (classPosition B.good P z + ω ^ sourceOrdinalRank G q) + 1 at h
  change chartType (Compile.compute G q B).board.good (compileLocalStair G q B P) =
    classPosition (Compile.compute G q B).board.good (compileLocalStair G q B P)
      (rankMk _ _ (compileRootPair G q B)) + 1 at top
  rw [top] at h
  exact (Ordinal.add_right_cancel 1).1 (by simpa only [Nat.cast_one] using h)


theorem baseType : chartType NativeLazyReceipt.Semantic.Polynomial.baseGood localStairBase = 1 := by
  let G := NativeLazyReceipt.Semantic.Polynomial.baseGood
  let P := localStairBase
  have e (c : RankClass G P) : c = classZero G P := by
    obtain ⟨q,rfl⟩ := Quotient.exists_rep c
    apply (rankMkZero G P q).2
    intro h
    rcases q with ⟨⟨a,b⟩,_⟩
    cases h
  let : Nonempty (RankClass G P) := ⟨classZero G P⟩
  let : Subsingleton (RankClass G P) := ⟨fun a b => (e a).trans (e b).symm⟩
  exact Ordinal.type_eq_one_of_unique _

theorem chartTypeTransport {M N : Carrier} (e : M=N) (G : Good M) (H : Good N)
    (P : LocalStair G) (Q : LocalStair H) : chartType G P = chartType H Q := by
  subst N
  rfl

theorem seedType : chartType CompileCanary.seed.good compileSeedStair = (1 : Ordinal) + 1 := by
  have e : CompileCanary.seed.desc.sem =
      Lift NativeLazyReceipt.Semantic.Polynomial.Base (.pair .leaf .leaf) := by
    change (Desc.lift .base .leaf).sem=_
    rw [compile_lift_sem]
    congr
    funext t;apply propext
    simp [Desc.sem,Desc.member,NativeLazyReceipt.Semantic.Polynomial.Base]
  let G := NativeLazyReceipt.Semantic.Polynomial.baseGood
  let P := localStairBase
  have hi : ¬NativeLazyReceipt.Semantic.Polynomial.Base (Marker .leaf) := by intro h;cases h
  have hr : NativeLazyReceipt.Semantic.Polynomial.Base .leaf := rfl
  have h := chartTypeTransport e CompileCanary.seed.good (G.lift hi hr)
    compileSeedStair (localStairLift G P .leaf hi hr)
  rw [h, liftType G P .leaf hi hr]
  exact congrArg (· + 1) baseType

theorem gameStepStrict {M : Carrier} (G : Good M) (P : LocalStair G)
    (q p : Paired M) (h : Step M p.val q.val) :
    classLt G P (rankMk G P p) (rankMk G P q) := by
  obtain ⟨ha,s,rfl⟩ := (stepIffAct G q p).mp h
  have hq : rankMk G P q ≠ classZero G P := fun e => ((rankMkZero G P q).mp e) ha
  change classLt G P (classMul G P (rankMk G P q) (rankMk G P s)) (rankMk G P q)
  rw [classProductExact]
  by_cases hlt : classLt G P (rankMk G P s) (rankMk G P q)
  · rw [ite_eq_left (Or.inr hlt)]
    exact hlt
  · rw [ite_eq_right (fun h => h.elim hq hlt)]
    exact classZeroLower G P _ hq

/-- The ordinary ordinal position satisfies exactly the supremum
recursion over all actual legal right-multiplication moves. -/
theorem actorPositionRec {M : Carrier} (G : Good M) (P : LocalStair G) (q : Paired M) :
    classPosition G P (rankMk G P q) =
      ⨆ p : {p : Paired M // Step M p.val q.val}, classPosition G P (rankMk G P p.val) + 1 := by
  let a := classPosition G P (rankMk G P q)
  let v := fun p : {p : Paired M // Step M p.val q.val} =>
    classPosition G P (rankMk G P p.val) + 1
  change a = ⨆ p,v p
  apply le_antisymm
  · by_contra! h
    have hlt : (⨆ p,v p) < chartType G P :=
      lt_trans h (Ordinal.typein_lt_type (classLt G P) (rankMk G P q))
    obtain ⟨c,hc⟩ := Ordinal.typein_surj (classLt G P) hlt
    have lt : classLt G P c (rankMk G P q) := by
      apply (Ordinal.typein_lt_typein (classLt G P)).1
      rw [hc]
      exact h
    obtain ⟨p,rfl⟩ := Quotient.exists_rep c
    change lowerRank G p q at lt
    let t := act G q p
    have eq : rankMk G P t = rankMk G P p := Quotient.sound (lowerRankSelect G P lt)
    have step : Step M t.val q.val := (stepIffAct G q t).2 ⟨lt.1,p,rfl⟩
    have u := Ordinal.le_iSup v ⟨t,step⟩
    change classPosition G P (rankMk G P t) + 1 ≤ ⨆ p,v p at u
    rw [eq] at u
    change classPosition G P (rankMk G P p) = ⨆ p,v p at hc
    rw [hc] at u
    exact not_le_of_gt (lt_add_one _) u
  · apply Ordinal.iSup_le
    intro p
    exact Order.add_one_le_iff.2 ((Ordinal.typein_lt_typein (classLt G P)).2
      (gameStepStrict G P q p.val p.property))

/-- Actual move rank by well-founded recursion over the native game. -/
def gameOrdinalRank {M : Carrier} (G : Good M) : Paired M → Ordinal.{0} :=
  (InvImage.wf (fun q : Paired M => q.val) G.wf).fix
    (C := fun _ => Ordinal.{0}) (fun q rec =>
      ⨆ p : {p : Paired M // Step M p.val q.val}, rec p.val p.property + 1)

theorem gameRankIsPosition {M : Carrier} (G : Good M) (P : LocalStair G) (q : Paired M) :
    gameOrdinalRank G q = classPosition G P (rankMk G P q) := by
  induction q using (InvImage.wf (fun q : Paired M=>q.val) G.wf).induction with
  | h q ih =>
    unfold gameOrdinalRank
    rw [WellFounded.fix_eq, actorPositionRec G P q]
    congr 1
    funext p
    exact congrArg (· + 1) (ih p.val p.property)

theorem compileConcreteRank {S : Type} (G : SourceGraph S) (q : S) :
    gameOrdinalRank (Compile.compute G q CompileCanary.seed).board.good
      (compileRootPair G q CompileCanary.seed) = 1 + ω ^ sourceOrdinalRank G q := by
  rw [gameRankIsPosition _ (allCompiledStair G q)]
  have seed : boardType valuation CompileCanary.seed compileSeedStair = ordinalOps.succ 1 :=
    seedType
  have h := actualCompileGreatestType ordinalOps valuation G (sourceOrdinalRank G)
    (sourceOrdinalSpec G) q CompileCanary.seed compileSeedStair 1 seed (fun x h => by change ω ^ (0 : Ordinal) + ω ^ x = ω ^ x; rw [Ordinal.opow_zero]; exact absorbOne h)
  have top := typeOfGreatest (rankMk _ _ (compileRootPair G q CompileCanary.seed))
    (compileGreatestRank G q CompileCanary.seed compileSeedStair)
  change chartType (Compile.compute G q CompileCanary.seed).board.good (allCompiledStair G q) =
    classPosition (Compile.compute G q CompileCanary.seed).board.good (allCompiledStair G q)
      (rankMk _ _ (compileRootPair G q CompileCanary.seed)) + 1 at top
  change chartType (Compile.compute G q CompileCanary.seed).board.good (allCompiledStair G q) =
    (1 + ω ^ sourceOrdinalRank G q) + 1 at h
  rw [top] at h
  exact (Ordinal.add_right_cancel 1).1 (by simpa only [Nat.cast_one] using h)

/-- The exact rank for an arbitrary good seed quotient, not just the
    two-label seed. No supplied ordinal interpretation remains. -/
theorem compileConcreteArbitraryRank {S : Type} (G : SourceGraph S) (q : S)
    (B : PlainBoard) (P : LocalStair B.good) :
    gameOrdinalRank (Compile.compute G q B).board.good
      (compileRootPair G q B) =
      if G.active q then chartType B.good P + ω ^ sourceOrdinalRank G q
        else chartType B.good P := by
  rw [gameRankIsPosition _ (compileLocalStair G q B P)]
  have h := compileConcreteType G q B P
  have top := typeOfGreatest (rankMk _ _ (compileRootPair G q B))
    (compileGreatestRank G q B P)
  change chartType (Compile.compute G q B).board.good (compileLocalStair G q B P) =
    classPosition (Compile.compute G q B).board.good (compileLocalStair G q B P)
      (rankMk _ _ (compileRootPair G q B)) + 1 at top
  rw [top] at h
  exact (Ordinal.add_right_cancel 1).1 (by simpa only [Nat.cast_one] using h)

#print axioms compileConcreteArbitraryRank

#print axioms actorPositionRec
#print axioms gameRankIsPosition
#print axioms seedType
#print axioms compileConcreteRank
#print axioms ordinalOps
#print axioms valuation
#print axioms sourceOrdinalSpec
#print axioms sourceOrdinalLeastUpper
#print axioms compileConcreteType
#print axioms compileConcreteGreatestRank
end NativeConcreteOrdinal

