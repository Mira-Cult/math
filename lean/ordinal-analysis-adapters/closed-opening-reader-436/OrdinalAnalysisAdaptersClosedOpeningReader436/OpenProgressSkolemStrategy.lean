import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemChoice
import ParameterFreeReaders.BuchholzIDPrenex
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
local instance instOpsOpenProgressSkolemStrategy : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemStrategy : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "T" => ModelExpr parity s

/-- Composition of one supplied first-order definable function with
another such function; the output graph is actual finite syntax. -/
def compose1 (f g : T 1) : T 1 where
  value xs:=f.value (fun _=>g.value xs)
  graph := by
    let out : T 2 := ModelExpr.arg 0
    let h : T 2 := ⟨fun xs=>g.value (xs ∘ Fin.succ),liftGraph parity s g.graph⟩
    exact (out.binary h f.graph).congr (fun xs=>by
      change xs 0=f.value (Aperture.PRA.push (xs 0)
        (Aperture.PRA.push (g.value (xs ∘ Fin.succ)) Fin.elim0) ∘ Fin.succ) ↔ _
      have e : (Aperture.PRA.push (xs 0) (Aperture.PRA.push (g.value (xs ∘ Fin.succ)) Fin.elim0) ∘ Fin.succ)=
          (fun _ : Fin 1=>g.value (xs ∘ Fin.succ)) := by
        funext j
        exact Fin.cases rfl (fun j=>Fin.elim0 j) j
      rw [e])

/-- Numerical input is a packed universal tuple. Witness functions
are remembered at their original quantifier positions, along with
the number of universal entries on which they may depend. -/
structure Witness where
  position : Nat
  universals : Nat
  expr : T 1

structure StrategyState where
  position : Nat
  universals : Nat
  env : T 1
  witnesses : List (Witness parity s)

def initialStrategy (z : M) : StrategyState parity s :=
  ⟨0,0,ModelExpr.param (consN z Z),[]⟩

def universalExpr (u : Nat) : T 1 :=
  ModelExpr.slotTerm parity s (ModelExpr.param (lit u)) (ModelExpr.arg 0)

def stepStrategy (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (q : Bool) (a : StrategyState parity s) : StrategyState parity s :=
  if q then
    let v := universalExpr parity s a.universals
    ⟨a.position+1,a.universals+1,ModelExpr.two Candidates.envConsPR v a.env,a.witnesses⟩
  else
    let v := compose1 parity s (chooseWitness parity s i Y dY A) a.env
    ⟨a.position+1,a.universals,ModelExpr.two Candidates.envConsPR v a.env,
      a.witnesses++[⟨a.position+1,a.universals,v⟩]⟩

def runStrategy (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) : List Bool→StrategyState parity s→StrategyState parity s
  | [],a=>a
  | q::qs,a=>runStrategy i Y dY A qs (stepStrategy parity s i Y dY
      (Prenex.quantify qs A) q a)

def readState (a : StrategyState parity s) (u : M) : Nat→M :=
  decodedEnv parity s (a.env.value (fun _=>u))

theorem stepStrategyRead (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (q : Bool) (a : StrategyState parity s) (u : M)
    (h : s.evalWith ES HE i Y (Prenex.quant q A) (readState parity s a u)) :
    s.evalWith ES HE i Y A (readState parity s (stepStrategy parity s i Y dY A q a) u) := by
  cases q with
  | false =>
    change s.evalWith ES HE i Y A
      (decodedEnv parity s (at2 Candidates.envConsPR
        ((chooseWitness parity s i Y dY A).value (fun _=>a.env.value (fun _=>u)))
        (a.env.value (fun _=>u)))) 
    rw [decodedCons]
    exact chooseWitnessCorrect parity s i Y dY A _ h
  | true =>
    change s.evalWith ES HE i Y A
      (decodedEnv parity s (at2 Candidates.envConsPR (slot (lit a.universals) u)
        (a.env.value (fun _=>u))))
    rw [decodedCons]
    exact h _

theorem runStrategyRead (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (qs : List Bool) (a : StrategyState parity s) (u : M)
    (h : s.evalWith ES HE i Y (Prenex.quantify qs A) (readState parity s a u)) :
    s.evalWith ES HE i Y A (readState parity s (runStrategy parity s i Y dY A qs a) u) := by
  induction qs generalizing a with
  | nil=>exact h
  | cons q qs ih=>
    exact ih _ (stepStrategyRead parity s i Y dY _ q a u h)

/-- The actual dependence condition of Skolem functions: only the
first k slots of the universal tuple are ever observed. -/
def stable (k : Nat) (f : T 1) : Prop :=
  ∀ u v : M,(∀ j<k,slot (lit j) u=slot (lit j) v)→f.value (fun _=>u)=f.value (fun _=>v)

theorem stableMono {k l : Nat} {f : T 1} (hkl : k≤l) (h : stable parity s k f) :
    stable parity s l f := fun u v e=>h u v (fun j hj=>e j (Nat.lt_of_lt_of_le hj hkl))

theorem stableCompose (k : Nat) (f g : T 1) (h : stable parity s k g) :
    stable parity s k (compose1 parity s f g) := by
  intro u v he
  change f.value (fun _=>g.value (fun _=>u))=f.value (fun _=>g.value (fun _=>v))
  rw [h u v he]

theorem stableCons (k : Nat) (f g : T 1) (hf : stable parity s k f) (hg : stable parity s k g) :
    stable parity s k (ModelExpr.two Candidates.envConsPR f g) := by
  intro u v h
  change at2 Candidates.envConsPR (f.value (fun _=>u)) (g.value (fun _=>u))=
    at2 Candidates.envConsPR (f.value (fun _=>v)) (g.value (fun _=>v))
  rw [hf u v h,hg u v h]

theorem universalStable (k : Nat) : stable parity s (k+1) (universalExpr parity s k) := by
  intro u v h
  exact h k (Nat.lt_succ_self k)

def stateStable (a : StrategyState parity s) : Prop :=
    stable parity s a.universals a.env ∧
      ∀ w∈a.witnesses,stable parity s w.universals w.expr

theorem initialStable (z : M) : stateStable parity s (initialStrategy parity s z) :=
  ⟨fun _ _ _=>rfl,by simp [initialStrategy]⟩

theorem stepStable (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (q : Bool) (a : StrategyState parity s) (h : stateStable parity s a) :
    stateStable parity s (stepStrategy parity s i Y dY A q a) := by
  cases q with
  | true =>
    exact ⟨stableCons parity s _ _ _ (universalStable parity s _) (stableMono parity s (Nat.le_succ _) h.1),h.2⟩
  | false =>
    have hv := stableCompose parity s a.universals (chooseWitness parity s i Y dY A) a.env h.1
    refine ⟨stableCons parity s _ _ _ hv h.1,?_⟩
    intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact h.2 w hw
    · have e := List.mem_singleton.mp hw
      subst w
      exact hv

theorem runStable (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (qs : List Bool) (a : StrategyState parity s) (h : stateStable parity s a) :
    stateStable parity s (runStrategy parity s i Y dY A qs a) := by
  induction qs generalizing a with
  | nil=>exact h
  | cons q qs ih=>exact ih _ (stepStable parity s i Y dY _ q a h)

#print axioms runStrategyRead
#print axioms runStable
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
