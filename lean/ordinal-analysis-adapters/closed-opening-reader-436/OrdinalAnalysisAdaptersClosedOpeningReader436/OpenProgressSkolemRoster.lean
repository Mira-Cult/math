import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemStrategy
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local notation "D" => s.Definable ES HE

def rosterOK (a : StrategyState parity s) : Prop :=
  (a.witnesses.map Witness.position).Nodup ∧
  ∀ w∈a.witnesses,0<w.position ∧ w.position≤a.position

theorem initialRoster (z : M) : rosterOK parity s (initialStrategy parity s z) := by
  simp [rosterOK,initialStrategy]

theorem stepRoster (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (q : Bool) (a : StrategyState parity s) (h : rosterOK parity s a) :
    rosterOK parity s (stepStrategy parity s i Y dY A q a) := by
  cases q with
  | true =>
    exact ⟨h.1,fun w hw=>⟨(h.2 w hw).1,Nat.le_succ_of_le (h.2 w hw).2⟩⟩
  | false =>
    refine ⟨?_,?_⟩
    · change ((a.witnesses++[(⟨a.position+1,a.universals,compose1 parity s (chooseWitness parity s i Y dY A) a.env⟩ : Witness parity s)]).map Witness.position).Nodup
      rw [List.map_append,List.nodup_append]
      refine ⟨h.1,by simp,?_⟩
      intro n hn m hm
      simp at hm
      subst m
      obtain ⟨w,hw,he⟩ := List.mem_map.mp hn
      have hb := (h.2 w hw).2
      omega
    · intro w hw
      change w∈a.witnesses++[(⟨a.position+1,a.universals,compose1 parity s (chooseWitness parity s i Y dY A) a.env⟩ : Witness parity s)] at hw
      rcases List.mem_append.mp hw with hw|hw
      · exact ⟨(h.2 w hw).1,Nat.le_succ_of_le (h.2 w hw).2⟩
      · have e := List.mem_singleton.mp hw
        subst w
        exact ⟨Nat.zero_lt_succ _,Nat.le_refl _⟩

theorem runRoster (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (qs : List Bool) (a : StrategyState parity s) (h : rosterOK parity s a) :
    rosterOK parity s (runStrategy parity s i Y dY A qs a) := by
  induction qs generalizing a with
  | nil=>exact h
  | cons q qs ih=>exact ih _ (stepRoster parity s i Y dY _ q a h)

theorem stepRosterMem (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (q : Bool) (a : StrategyState parity s) (w : Witness parity s)
    (h : w∈a.witnesses) :
    w∈(stepStrategy parity s i Y dY A q a).witnesses := by
  cases q with
  | true=>exact h
  | false=>exact List.mem_append_left _ h

theorem runRosterMem (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (qs : List Bool) (a : StrategyState parity s) (w : Witness parity s)
    (h : w∈a.witnesses) :
    w∈(runStrategy parity s i Y dY A qs a).witnesses := by
  induction qs generalizing a with
  | nil=>exact h
  | cons q qs ih=>exact ih _ (stepRosterMem parity s i Y dY _ q a w h)

theorem newWitnessMem (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (qs : List Bool) (a : StrategyState parity s) :
    (⟨a.position+1,a.universals,compose1 parity s (chooseWitness parity s i Y dY (Prenex.quantify qs A)) a.env⟩ :
      Witness parity s)∈(runStrategy parity s i Y dY A (false::qs) a).witnesses := by
  apply runRosterMem parity s i Y dY A qs (stepStrategy parity s i Y dY (Prenex.quantify qs A) false a)
  exact List.mem_append_right _ (List.mem_singleton_self _)

#print axioms runRoster
#print axioms newWitnessMem
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
