import OrdinalAnalysis.Capability.Resource
import OrdinalAnalysis.Refutation
import GradedClocks.ClosedOpening.Arrow
import ClockWidthZero
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.WidthZero
open OrdinalAnalysis OrdinalAnalysis.Operational
open Aperture.Graded NativeQuery.ClockFiniteLower
abbrev V := Box Nat Nat
abbrev I := Op Nat Nat
abbrev St := State Nat Nat
abbrev Word := List Nat

def run (s : St) (w : Word) := Aperture.Arrow.play (clock 0 0) s w

def afterLaunch (p : Nat) : St := step (clock 0 0) .dot [] p .launch

def admitted (p : Nat) (w : Word) : Prop := (run (afterLaunch p) w).isSome = true

theorem finiteLaunch (p : Nat) : FiniteStops (clock 0 0) (afterLaunch p) := by
  change FiniteStops (clock 0 0) (.run .dot [.build p [wrap 0 .dot],.observe])
  apply buildZeroFinite
  · intro y hy
    obtain rfl:=List.mem_singleton.mp hy
    exact wrapNoGate _ _ (by intro _ _ _ e; simp [atom] at e)
  · intro y hy
    exact observeNoGate 0 0 y [] hy

theorem runHeight {s : St} {n : Nat} (h : HeightLe (clock 0 0) n s)
    {w : Word} (hw : (run s w).isSome = true) : w.length≤n := by
  induction w generalizing s n with
  | nil => simp
  | cons a w ih =>
    cases s with
    | blocked => contradiction
    | run x k =>
      cases k with
      | nil => contradiction
      | cons o k =>
        cases n with
        | zero => contradiction
        | succ n =>
          have hh : (run (step (clock 0 0) x k a o) w).isSome=true := hw
          exact Nat.succ_le_succ (ih (h a) hh)

theorem noHeightPath (n : Nat) (s : St) (h : ¬ HeightLe (clock 0 0) n s) :
    ∃ w : Word, w.length=n+1 ∧ (run s w).isSome=true := by
  induction n generalizing s with
  | zero =>
    cases s with
    | blocked => exact False.elim (h trivial)
    | run x k =>
      cases k with
      | nil => exact False.elim (h trivial)
      | cons o k => exact ⟨[0],rfl,rfl⟩
  | succ n ih =>
    cases s with
    | blocked => exact False.elim (h trivial)
    | run x k =>
      cases k with
      | nil => exact False.elim (h trivial)
      | cons o k =>
        classical
        change ¬ ∀ a,HeightLe (clock 0 0) n (step (clock 0 0) x k a o) at h
        obtain ⟨a,ha⟩:=not_forall.mp h
        obtain ⟨w,hw,hr⟩:=ih _ ha
        exact ⟨a::w,by simp [hw],hr⟩

noncomputable def exactBound (p : Nat) : Nat := by
 classical
 exact Nat.find (finiteLaunch p)

theorem boundHeight (p : Nat) : HeightLe (clock 0 0) (exactBound p) (afterLaunch p) :=
 by
  classical
  exact Nat.find_spec (finiteLaunch p)

theorem costUpper : Capability.Resource.HistoryCostUpper admitted List.length exactBound :=
 fun p _w h=>runHeight (boundHeight p) h

theorem costAttained : Capability.Resource.HistoryCostAttained admitted List.length exactBound := by
 classical
 intro p
 cases h : exactBound p with
 | zero => exact ⟨[],rfl,rfl⟩
 | succ n =>
   have hn : ¬ HeightLe (clock 0 0) n (afterLaunch p) := by
     intro hn
     have he := Nat.find_min' (finiteLaunch p) hn
     change exactBound p≤n at he
     omega
   obtain ⟨w,hw,hr⟩:=noHeightPath n (afterLaunch p) hn
   exact ⟨w,hr,hw⟩

def terminal : St → Prop
 | .blocked => True
 | .run _ k => k=[]

theorem runAppend (s : St) (u v : Word) :
    run s (u++v)=(run s u).bind (fun t=>run t v) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
    cases s with
    | blocked => rfl
    | run x k =>
      cases k with
      | nil => rfl
      | cons o k => exact ih _

/-- A prefix attaining the exact maximum cannot have any active
instruction remaining. Blocked and successfully done states both count. -/
theorem maximalTerminal (p : Nat) {w : Word} {s : St}
    (hr : run (afterLaunch p) w=some s) (h : w.length=exactBound p) :
    terminal s := by
  cases s with
  | blocked => trivial
  | run x k =>
    cases k with
    | nil => rfl
    | cons o k =>
      have he : run (.run x (o::k)) [0]=some (step (clock 0 0) x k 0 o) := rfl
      have hw : admitted p (w++[0]) := by
        unfold admitted
        rw [runAppend,hr]
        change (run (.run x (o::k)) [0]).isSome=true
        rw [he]; rfl
      have hu:=costUpper p _ hw
      simp only [List.length_append,List.length_cons,List.length_nil] at hu
      omega

theorem terminalAttainment (p : Nat) :
    ∃ w s, run (afterLaunch p) w=some s ∧ w.length=exactBound p ∧ terminal s := by
  obtain ⟨w,hw,hlen⟩:=costAttained p
  obtain ⟨s,hs⟩:=Option.isSome_iff_exists.mp hw
  exact ⟨w,s,hs,hlen,maximalTerminal p hs hlen⟩

#print axioms maximalTerminal
#print axioms terminalAttainment

/-- All legal launch choices at width zero, with no allowance bound. -/
def unboundedAdmitted (_ : Unit) (w : Word) : Prop := (run start w).isSome=true

theorem repeatedFeed (n p : Nat) (h : n≤p) (x : V) (l : List V) (k : List I) :
    (run (.run x (.build p l::k)) (List.replicate n 2)).isSome=true := by
 induction n generalizing p k with
 | zero => rfl
 | succ n ih =>
   cases p with
   | zero => omega
   | succ p =>
     change (run (.run x (.build p l::.second p l::k)) (List.replicate n 2)).isSome=true
     exact ih p (by omega) _

theorem unboundedCost (b : Nat) : ∃ w : Word, unboundedAdmitted () w ∧ b<w.length := by
 let p := b+1
 refine ⟨p::List.replicate p 2,?_,by simp [p]⟩
 change (run (afterLaunch p) (List.replicate p 2)).isSome=true
 exact repeatedFeed p p le_rfl .dot [wrap 0 .dot] [.observe]

theorem noUnboundedHistoryUpper (bound : Unit → Nat) :
    ¬ Capability.Resource.HistoryCostUpper unboundedAdmitted List.length bound := by
 intro h
 obtain ⟨w,hw,hlen⟩:=unboundedCost (bound ())
 exact (Nat.not_lt_of_ge (h () w hw)) hlen

structure HistoryCostProfile (Input : Type) where
  admitted : Input → Word → Prop
  cost : Word → Nat
  bound : Input → Nat

abbrev HistoryUpperDictionary {Input : Type} (p : HistoryCostProfile Input) :=
  Capability.Resource.HistoryCostUpper p.admitted p.cost p.bound
abbrev HistoryAttainedDictionary {Input : Type} (p : HistoryCostProfile Input) :=
  Capability.Resource.HistoryCostAttained p.admitted p.cost p.bound

noncomputable def historyProfile : Adapters.Profile
    ⟨"Z_2", "grade-zero width-zero histories (fixed launch allowance)", none⟩ (HistoryCostProfile Nat) :=
  ⟨⟨admitted,List.length,exactBound⟩⟩

def unrestrictedHistoryProfile (bound : Unit→Nat) : Adapters.Profile
    ⟨"Z_2", "grade-zero width-zero histories (unrestricted launch)", none⟩ (HistoryCostProfile Unit) :=
  ⟨⟨unboundedAdmitted,List.length,bound⟩⟩

noncomputable scoped instance providesHistoryUpper : Adapters.Provides historyProfile HistoryUpperDictionary :=
  Adapters.provide _ _ costUpper
noncomputable scoped instance providesHistoryAttained : Adapters.Provides historyProfile HistoryAttainedDictionary :=
  Adapters.provide _ _ costAttained
scoped instance refutesUnrestrictedHistoryUpper (bound : Unit→Nat) :
    Adapters.Refutes (unrestrictedHistoryProfile bound) HistoryUpperDictionary :=
  Adapters.refute _ _ (noUnboundedHistoryUpper bound)

open scoped OrdinalAnalysisAdapters.WidthZero in
noncomputable example : Adapters.Provides historyProfile HistoryUpperDictionary := inferInstance
open scoped OrdinalAnalysisAdapters.WidthZero in
noncomputable example : Adapters.Provides historyProfile HistoryAttainedDictionary := inferInstance
open scoped OrdinalAnalysisAdapters.WidthZero in
example (bound : Unit→Nat) : Adapters.Refutes (unrestrictedHistoryProfile bound) HistoryUpperDictionary := inferInstance

#print axioms providesHistoryUpper
#print axioms providesHistoryAttained
#print axioms refutesUnrestrictedHistoryUpper
#print axioms costUpper
#print axioms costAttained
#print axioms noUnboundedHistoryUpper
end OrdinalAnalysisAdapters.WidthZero
