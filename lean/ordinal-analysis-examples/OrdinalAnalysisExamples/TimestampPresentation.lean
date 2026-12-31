import OrdinalAnalysisExamples.BlockDegree
import OrdinalAnalysisMathlib.NumericalReindex
import OrdinalAnalysisMathlib.TimestampBlocks

set_option autoImplicit false
namespace OrdinalAnalysisMathlib.TimestampPresentation
open OrdinalProperties OrdinalProperties.RelativeSearch
open OrdinalAnalysisMathlib.NumericalReindex OrdinalAnalysisMathlib.TimestampBlocks
open OrdinalAnalysisMathlib.EffectiveRanks
open Ordinal Primrec
noncomputable section

def legal (h : Hit) (n : Nat) : Prop := rawLegal h n=true
instance (h : Hit) : DecidablePred (legal h) := fun n => inferInstanceAs (Decidable (rawLegal h n=true))

def endCode (k : Nat) := blockCode ⟨k,none⟩
theorem endCodeEq (k : Nat) : endCode k=Nat.pair k 0+1 := rfl
theorem endCodePR : Primrec endCode := Primrec.succ.comp (Primrec₂.natPair.comp Primrec.id (Primrec.const 0))
theorem endCodeMono : StrictMono endCode := fun _ _ ab => Nat.succ_lt_succ (Nat.pair_lt_pair_left 0 ab)
theorem endLegal (h : Hit) (k : Nat) : legal h (endCode k) := (rawLegalExact h ⟨k,none⟩).mpr trivial

theorem legalInf (h : Hit) : (Set.ofPred (legal h)).Infinite := by
  have e : Function.Injective (fun k=> (⟨endCode k,endLegal h k⟩ : {n // legal h n})) :=
    fun _ _ eq => endCodeMono.injective (congrArg Subtype.val eq)
  exact Set.infinite_coe_iff.mp (Infinite.of_injective _ e)

theorem enumeratePR (H : Schedule) : Primrec (Nat.nth (legal H.hit)) :=
  nthPR (legal H.hit) ((Primrec.eq.comp (rawLegalPR H.test) (Primrec.const true))) (legalInf H.hit)
    endCode endCodePR (boundOfEndpoints (legal H.hit) endCode endCodeMono (endLegal H.hit))

def less (h : Hit) (a b : Nat) : Prop := rawLess (Nat.nth (legal h) a) (Nat.nth (legal h) b)=true
instance (h : Hit) : DecidableRel (less h) := fun a b =>
  inferInstanceAs (Decidable (rawLess (Nat.nth (legal h) a) (Nat.nth (legal h) b)=true))

theorem lessPR (H : Schedule) : PrimrecRel (less H.hit) :=
  Primrec.eq.comp (rawLessPR.comp ((enumeratePR H).comp Primrec.fst)
    ((enumeratePR H).comp Primrec.snd)) (Primrec.const true)

def times (H : Schedule) : Times H.hit where
  time := H.stage
  found := fun _ _ t => H.stage_unique t
  absent := by
    intro n ne
    by_cases h : H.member n
    · exact H.stage_hit h
    · exact False.elim (ne (by simp [Schedule.stage,h]))

def rawIso (H : Schedule) : Subrel (fun a b=>rawLess a b=true) (legal H.hit) ≃r natTop := by
  have h := actualBlockIsomorphism (times H)
  refine ⟨Equiv.ofBijective (fun a : {n // legal H.hit n} => exactBlockMark (times H) a.val) ⟨?_,?_⟩,?_⟩
  · exact fun a b eq => Subtype.ext (h.2.1 a.val b.val a.property b.property eq)
  · intro k
    obtain ⟨a,ha,eq⟩ := h.2.2 k
    exact ⟨⟨a,ha⟩,eq⟩
  · intro a b
    exact (h.1 a.val b.val a.property b.property).symm

def iso (H : Schedule) : less H.hit ≃r natTop :=
  (relIso (legal H.hit) (legalInf H.hit) (fun a b=>rawLess a b=true)).trans (rawIso H)

def topIso : natTop ≃r ((· < ·) : WithTop Nat→WithTop Nat→Prop) := by
  let e : Option Nat ≃ WithTop Nat :=
    ⟨fun a=>match a with | none=>⊤ | some n=>(n : WithTop Nat),
      fun a=>match a with | none=>none | some n=>some n,
      fun a=>by cases a <;> rfl,fun a=>by cases a <;> rfl⟩
  refine ⟨e,?_⟩
  intro a b
  cases a <;> cases b <;> simp [e,natTop]

instance natTopWO : IsWellOrder (Option Nat) natTop := topIso.toRelEmbedding.isWellOrder

instance (H : Schedule) : IsWellOrder Nat (less H.hit) := (iso H).toRelEmbedding.isWellOrder

theorem order (H : Schedule) : Ordinal.type (less H.hit)=Ordinal.omega0+1 := by
  rw [(iso H).ordinalType_congr,topIso.ordinalType_congr,show Ordinal.type ((· < ·) : WithTop Nat→WithTop Nat→Prop)=typeLT (WithTop Nat) from rfl,
    Ordinal.type_lt_withTop]
  exact congrArg (· + 1) Ordinal.type_nat_lt

def lowIncl : InitialSeg ((· < ·) : Nat→Nat→Prop) natTop where
  toRelEmbedding := ⟨⟨Option.some,Option.some_injective _⟩,by rfl⟩
  mem_range_of_rel' := by
    intro a b hab
    cases b with
    | none => contradiction
    | some b => exact ⟨b,rfl⟩

theorem lowValue (n : Nat) : Ordinal.typein natTop (some n)=n :=
  (Ordinal.typein_apply lowIncl n).trans (Ordinal.typein_lt_nat n)

theorem topValue : Ordinal.typein natTop none=Ordinal.omega0 := by
  apply le_antisymm
  · have h : Ordinal.typein natTop none<Ordinal.omega0+1 := by
      have e : Ordinal.type natTop=Ordinal.omega0+1 := by
        rw [topIso.ordinalType_congr,show Ordinal.type ((· < ·) : WithTop Nat→WithTop Nat→Prop)=typeLT (WithTop Nat) from rfl,
          Ordinal.type_lt_withTop]
        exact congrArg (· + 1) Ordinal.type_nat_lt
      rw [←e]
      exact Ordinal.typein_lt_type natTop none
    rw [←Order.succ_eq_add_one,Order.lt_succ_iff] at h
    exact h
  · by_contra! h
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp h
    exact (Option.some_ne_none n) (Ordinal.typein_injective natTop
      ((lowValue n).trans hn.symm))

theorem value (H : Schedule) (x : Nat) :
    Ordinal.typein (less H.hit) x=Ordinal.typein natTop (exactBlockMark (times H) (Nat.nth (legal H.hit) x)) :=
  (Ordinal.typein_apply (iso H).toInitialSeg x).symm

theorem notTopIff (H : Schedule) (x : Nat) :
    x≠omegaTop (less H.hit) (order H) ↔ Nat.nth (legal H.hit) x≠0 := by
  have h := value H x
  constructor
  · intro ne zero
    have e : Ordinal.typein (less H.hit) x=Ordinal.omega0 := by simpa [zero,exactBlockMark,topValue] using h
    exact ne (Ordinal.typein_injective _ (e.trans (omegaTop_value _ _).symm))
  · intro ne eq
    have v := omegaTop_value (less H.hit) (order H)
    rw [←eq] at v
    rw [h,exactBlockMark,ite_eq_right ne,lowValue] at v
    exact (Ordinal.natCast_lt_omega0 _).ne v

theorem positionValue (H : Schedule) (x : Nat) (hx : x≠omegaTop (less H.hit) (order H)) :
    omegaPosition (less H.hit) (order H) x=Blocks.position (times H) (blockDecode (Nat.nth (legal H.hit) x)) := by
  have h := value H x
  rw [omegaPosition_value _ _ _ hx,exactBlockMark,ite_eq_right ((notTopIff H x).mp hx),lowValue] at h
  exact_mod_cast h

theorem sumStart (H : Schedule) (n : Nat) :
    Blocks.start (times H) n=prefixSum (fun i=>max i (H.stage i)+2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Blocks.startNext,ih]
    rfl

def profile (H : Schedule) : BlockProfile (less H.hit) (order H) H := by
  let ep : Nat→Nat := fun k=>Nat.count (legal H.hit) (endCode k)
  have endEq (k : Nat) : Nat.nth (legal H.hit) (ep k)=endCode k :=
    Nat.nth_count (endLegal H.hit k)
  have nt (k : Nat) : ep k≠omegaTop (less H.hit) (order H) :=
    (notTopIff H _).mpr (by rw [endEq]; simp [endCodeEq])
  refine ⟨fun x=>blockIndex (Nat.nth (legal H.hit) x),ep,blockIndexPR.comp (enumeratePR H),
    (countPR (legal H.hit) ((Primrec.eq.comp (rawLegalPR H.test) (Primrec.const true)))).comp endCodePR,nt,?_,?_⟩
  · intro k
    rw [positionValue H _ (nt k),endEq,show blockDecode (endCode k)=⟨k,none⟩ from blockCodec _]
    change H.stage k ≤ Blocks.start (times H) k+(max k (H.stage k)+1)
    omega
  · intro x hx
    rw [positionValue H _ hx]
    have n0 := (notTopIff H x).mp hx
    have ld : Blocks.legal H.hit (blockDecode (Nat.nth (legal H.hit) x)) := by
      apply (rawLegalExact H.hit _).mp
      rw [positiveBlockCodec _ n0]
      exact Nat.nth_mem_of_infinite (legalInf H.hit) x
    have h := (Blocks.between (times H) ld).2
    rw [sumStart H] at h
    unfold blockIndex blockDecode at *
    cases he : Nat.unpair (Nat.nth (legal H.hit) x - 1) with
    | mk n s => by_cases q : s=0 <;> simpa [he,q] using h

theorem actualTimestampDichotomy (H : Schedule) (O : Set (Nat→.Nat)) :
    ((∃ c : Nat→Bool, ComputableIn O c ∧ ∀ k, c k=true ↔ H.member k) ↔
     (∃ b : Nat→Nat, ComputableIn O b ∧ ∀ x, x≠omegaTop (less H.hit) (order H) →
        omegaPosition (less H.hit) (order H) x≤b x)) :=
  timestampBoundIff (profile H)

/-- The Article 1 timestamp presentation on all N realizes the exact
oracle-relative batch alternatives of Article 5. The single-query
minimum is omega, independently of the oracle. -/
theorem actualTimestampOptima (H : Schedule) (O : Set (Nat→.Nat)) :
    ((∃ c : Nat→Bool, ComputableIn O c ∧ ∀ k, c k=true ↔ H.member k) →
      ∃ W : OrdinalAnalysis.Capability.Strategy.RestrictedStrategyOptimality
        (OrdinalAnalysis.ReadingAdversary.batchProblem (less H.hit)) (· ≤ ·) Order.succ
        (ReadingRanks.strategyRank (less H.hit)) (ReadingRanks.strategyRanks (less H.hit))
        (OracleComputableStrategy O),
        ReadingRanks.strategyRank (less H.hit) W.strategy []=2) ∧
    ((¬∃ c : Nat→Bool, ComputableIn O c ∧ ∀ k, c k=true ↔ H.member k) →
      ∃ W : OrdinalAnalysis.Capability.Strategy.RestrictedStrategyOptimality
        (OrdinalAnalysis.ReadingAdversary.batchProblem (less H.hit)) (· ≤ ·) Order.succ
        (ReadingRanks.strategyRank (less H.hit)) (ReadingRanks.strategyRanks (less H.hit))
        (OracleComputableStrategy O),
        ReadingRanks.strategyRank (less H.hit) W.strategy []=Ordinal.omega0) := by
  have hc : Computable₂ (fun x y => decide (less H.hit x y)) := (lessPR H).decide.to_comp
  have D := effectiveBatchDichotomy (less H.hit) (order H) hc O
  exact ⟨fun yes=>D.1 ((actualTimestampDichotomy H O).mp yes),
    fun no=>D.2 (fun b=>no ((actualTimestampDichotomy H O).mpr b))⟩

noncomputable def actualTimestampSingle (H : Schedule) (O : Set (Nat→.Nat)) :=
  effectiveSingleOptimality (less H.hit) (order H) (lessPR H).decide.to_comp O

#print axioms actualTimestampOptima
#print axioms actualTimestampSingle
#print axioms actualTimestampDichotomy
end
end OrdinalAnalysisMathlib.TimestampPresentation
