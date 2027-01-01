import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLStabilization
import OrdinalAnalysisAdaptersGroundReaderFunctional436.OracleEnvelope
/-! Actual characteristic program of the finite WKL prefix, and its
local tree/fork/unbounded properties at the supplied depth. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace Ground.RelativeFrontend
open Aperture.Bridge Aperture.Batch Aperture.Code Ground.Small Ground.Small.Op
open L2Logic.WKL0

def memberWitness : Block :=
  app₂ (.embed (eqIf (.proj 0) (.proj 1) .zero (inc .zero)))
    (app₂ prefixRead (left (.proj 1)) (.proj 0)) (right (.proj 1))

theorem memberWitnessExact (f : Oracle) (m d k : Nat) :
    Sat memberWitness f m (encode d k) ↔ run prefixRead f d m=k := by
  unfold Sat memberWitness run
  rw [evApp₂,run,RPR.embed_eval,runEq,evApp₂,evLeft,evRight]
  change (if run prefixRead f (decode (encode d k)).1 m=(decode (encode d k)).2 then 0 else 1)=0 ↔ _
  rw [decoded]
  split <;> simp_all [run]

def finiteBranch : Block :=
  app₂ (decision memberWitness) (app .succ (.proj 0)) (pair (.proj 0) (.proj 1))

theorem finiteBranchExact (f : Oracle) (d k : Nat) :
    run finiteBranch f d k=0 ↔ ∃ m≤d,run prefixRead f d m=k := by
  unfold finiteBranch run
  rw [evApp₂,evApp,evPair]
  change run (decision memberWitness) f (d+1) (encode d k)=0 ↔ _
  rw [decisionExact]
  exact ⟨fun ⟨m,hm,h⟩=>⟨m,by omega,(memberWitnessExact f m d k).mp h⟩,
    fun ⟨m,hm,h⟩=>⟨m,by omega,(memberWitnessExact f m d k).mpr h⟩⟩

theorem decisionBinary (b : Block) (f : Oracle) (N e : Nat) :
    run (decision b) f N e≤1 := by
  unfold decision run
  rw [evPick]
  change (if run (noWitness b) f N e=0 then 1 else 0)≤1
  split <;> omega

theorem finiteBranchBinary (f : Oracle) (d k : Nat) :
    run finiteBranch f d k≤1 := by
  unfold finiteBranch run
  rw [evApp₂]
  exact decisionBinary _ _ _ _

private theorem powStepPos (n : Nat) : 0<2^n := Nat.pow_pos (by decide)
private theorem powLe {a b : Nat} (h : a≤b) : (2:Nat)^a≤2^b := by
  induction b with
  | zero=>
    have e:a=0:=by omega
    subst a
    exact Nat.le_refl _
  | succ b ih=>
    by_cases e:a=b+1
    · subst a; exact Nat.le_refl _
    · rw [Nat.pow_succ]
      have le:=ih (by omega)
      omega

theorem layerIndexUnique {a b k : Nat} (ha : InLayer a k) (hb : InLayer b k) : a=b := by
  by_cases e:a=b
  · exact e
  · exfalso
    by_cases lt:a<b
    · have h:=powLe (a:=a+1) (b:=b) (by omega)
      have := ha.2; have := hb.1; omega
    · have h:=powLe (a:=b+1) (b:=a) (by omega)
      have := hb.2; have := ha.1; omega

theorem finiteBranchSubset (f : Oracle) (d : Nat)
    (tree : IsTree (fun k=>f k=0)) (unbounded : IsUnbounded (fun k=>f k=0)) :
    ∀ k,run finiteBranch f d k=0→f k=0 := by
  intro k hk
  obtain ⟨m,md,rfl⟩:=(finiteBranchExact f d k).mp hk
  exact (prefixReadLayer f d m md tree unbounded).1

theorem finiteBranchTree (f : Oracle) (d : Nat)
    (tree : IsTree (fun k=>f k=0)) (unbounded : IsUnbounded (fun k=>f k=0)) :
    IsTree (fun k=>run finiteBranch f d k=0) := by
  constructor
  · intro h
    exact tree.1 (finiteBranchSubset f d tree unbounded 0 h)
  · intro k pos children
    have ex : ∃ m≤d,run prefixRead f d m=k+k ∨ run prefixRead f d m=k+k+1 := by
      rcases children with h|h
      · obtain ⟨m,md,h⟩:=(finiteBranchExact f d _).mp h
        exact ⟨m,md,.inl h⟩
      · obtain ⟨m,md,h⟩:=(finiteBranchExact f d _).mp h
        exact ⟨m,md,.inr h⟩
    obtain ⟨m,md,eq⟩:=ex
    have layer:=(prefixReadLayer f d m md tree unbounded).2
    have mp : 0<m := by
      by_cases e:m=0
      · subst m
        simp [InLayer] at layer
        rcases eq with e|e <;> omega
      · omega
    have e:=prefixReadParent f d (m-1) (by omega)
    have hm : m-1+1=m := by omega
    rw [hm] at e
    apply (finiteBranchExact f d k).mpr
    refine ⟨m-1,by omega,?_⟩
    rcases eq with h|h <;> omega

theorem finiteBranchNoFork (f : Oracle) (d : Nat)
    (tree : IsTree (fun k=>f k=0)) (unbounded : IsUnbounded (fun k=>f k=0)) :
    ∀ k,¬(run finiteBranch f d (k+k)=0 ∧ run finiteBranch f d (k+k+1)=0) := by
  intro k h
  obtain ⟨a,ad,ea⟩:=(finiteBranchExact f d _).mp h.1
  obtain ⟨b,bd,eb⟩:=(finiteBranchExact f d _).mp h.2
  have la:=(prefixReadLayer f d a ad tree unbounded).2
  have lb:=(prefixReadLayer f d b bd tree unbounded).2
  rw [ea] at la
  rw [eb] at lb
  have same : InLayer a (k+k+1) := by
    refine ⟨by have :=la.1; omega,?_⟩
    have upper:=la.2
    rw [Nat.pow_succ] at upper ⊢
    omega
  have eq:=layerIndexUnique same lb
  subst b
  omega

theorem finiteBranchUnboundedThrough (f : Oracle) (d : Nat)
    (tree : IsTree (fun k=>f k=0)) (unbounded : IsUnbounded (fun k=>f k=0)) :
    ∀ k<2^d,∃ j>k,run finiteBranch f d j=0 := by
  intro k hk
  refine ⟨run prefixRead f d d,?_ ,(finiteBranchExact f d _).mpr ⟨d,Nat.le_refl _,rfl⟩⟩
  have lo:=(prefixReadLayer f d d (Nat.le_refl _) tree unbounded).2.1
  omega

#print axioms finiteBranchExact
#print axioms finiteBranchTree
#print axioms finiteBranchNoFork
#print axioms finiteBranchUnboundedThrough
end Ground.RelativeFrontend
