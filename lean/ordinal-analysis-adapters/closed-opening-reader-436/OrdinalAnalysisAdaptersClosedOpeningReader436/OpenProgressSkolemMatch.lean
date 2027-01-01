import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemExecution
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemTuple
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemValues
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemRoster
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSkolemMatch : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemMatch : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE

structure PlanMatch (a : StrategyState parity s) (b : SemState parity s) (u : M) : Prop where
  pos : a.position=b.position
  count : a.universals=b.universals
  env : a.env.value (fun _=>u)=b.env
  prefixWidth : width b.uPrefix=lit a.universals
  prefixSlots : ∀ j<a.universals,slot (lit j) b.uPrefix=slot (lit j) u

theorem initialMatch (u z : M) : PlanMatch parity s (initialStrategy parity s z) (semInit parity s z) u :=
  ⟨rfl,rfl,rfl,widthNil,fun _j hj=>False.elim (Nat.not_lt_zero _ hj)⟩

theorem matchUniversal (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (F : M→M) (a : StrategyState parity s) (b : SemState parity s) (u : M)
    (h : PlanMatch parity s a b u) :
    PlanMatch parity s (stepStrategy parity s i Y dY A true a)
      (semStep parity s F (fun j=>slot (lit j) u) true b) u := by
  refine ⟨congrArg Nat.succ h.pos,congrArg Nat.succ h.count,?_,?_,?_⟩
  · change at2 Candidates.envConsPR (slot (lit a.universals) u) (a.env.value (fun _=>u))=
      consN (slot (lit b.universals) u) b.env
    rw [packedCons parity s,h.count,h.env]
  · change width (pathPush parity s b.uPrefix (slot (lit b.universals) u))=lit (a.universals+1)
    rw [pathPushWidth,h.prefixWidth]
    rfl
  · intro j hj
    change j<a.universals+1 at hj
    change slot (lit j) (pathPush parity s b.uPrefix (slot (lit b.universals) u))=slot (lit j) u
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|hj
    · rw [pathPushOld parity s _ _ _ (by rw [h.prefixWidth];exact litLt parity s j _ hj)]
      exact h.prefixSlots j hj
    · subst j
      rw [←h.prefixWidth,pathPushLast,h.prefixWidth,h.count]

theorem matchExistential (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (a : StrategyState parity s) (b : SemState parity s) (u : M)
    (h : PlanMatch parity s a b u) (ws : List (Witness parity s))
    (nd : (ws.map Witness.position).Nodup)
    (present : (⟨a.position+1,a.universals,compose1 parity s (chooseWitness parity s i Y dY A) a.env⟩ :
      Witness parity s)∈ws)
    (stableW : stable parity s a.universals (compose1 parity s (chooseWitness parity s i Y dY A) a.env)) :
    PlanMatch parity s (stepStrategy parity s i Y dY A false a)
      (semStep parity s (assigned parity s Y dY ws) (fun j=>slot (lit j) u) false b) u := by
  refine ⟨congrArg Nat.succ h.pos,h.count,?_,h.prefixWidth,h.prefixSlots⟩
  change at2 Candidates.envConsPR
      ((compose1 parity s (chooseWitness parity s i Y dY A) a.env).value (fun _=>u))
      (a.env.value (fun _=>u))=
    consN (assigned parity s Y dY ws (pairN (lit (b.position+1)) b.uPrefix)) b.env
  rw [packedCons parity s,h.env,←h.pos]
  have he := witnessAssigned parity s Y dY ws _ present nd (Nat.zero_lt_succ _) b.uPrefix
  rw [he]
  congr 1
  exact (stableW b.uPrefix u h.prefixSlots).symm

theorem runMatch (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (qs : List Bool) (a : StrategyState parity s) (b : SemState parity s) (u : M)
    (h : PlanMatch parity s a b u)
    (ok : rosterOK parity s (runStrategy parity s i Y dY A qs a))
    (stableFinal : stateStable parity s (runStrategy parity s i Y dY A qs a)) :
    PlanMatch parity s (runStrategy parity s i Y dY A qs a)
      (semRun parity s (assigned parity s Y dY (runStrategy parity s i Y dY A qs a).witnesses)
        (fun j=>slot (lit j) u) qs b) u := by
  induction qs generalizing a b with
  | nil=>exact h
  | cons q qs ih=>
    let a' := stepStrategy parity s i Y dY (Prenex.quantify qs A) q a
    let ws := (runStrategy parity s i Y dY A (q::qs) a).witnesses
    let b' := semStep parity s (assigned parity s Y dY ws) (fun j=>slot (lit j) u) q b
    apply ih a' b' _ ok stableFinal
    cases q with
    | true=>exact matchUniversal parity s i Y dY _ _ a b u h
    | false=>
      have hm := newWitnessMem parity s i Y dY A qs a
      exact matchExistential parity s i Y dY _ a b u h _ ok.1 hm (stableFinal.2 _ hm)

#print axioms runMatch
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
