import SourceProofTransport.Indexed.StockIndexedWitnessGeometry
import SourceProofTransport.Lazy.StockLazyUnifiedPreparationShape

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedQuantifierRoster
open Z3Source RichGentzen
open StockIndexedCutTree (Frame)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockCanonicalArc (Wanted eigenRecipe)
open StockCanonicalArcAll (WitnessWanted specializes)
open StockLazyLogicalPlan (recipeChoices scopeFrame guardSteps)
open StockLazyUnifiedPreparation (Geometry IsUnary IsJoined)
open StockIndexedWitnessGeometry (Admitted)

abbrev EigenPick {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (W : Wanted) : Prop :=
  eigenRecipe (scopeFrame u.source.cursor) u.source.cursor.ctx u.source.path
    u.source.cursor.targetPath u.source.cursor.proof = some W

abbrev WitnessPick {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (W : WitnessWanted) : Prop :=
  specializes (scopeFrame u.source.cursor) u.source.cursor.ctx u.source.path
    u.source.cursor.targetPath u.source.cursor.proof = some W

structure EigenRoster {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (W : Wanted) : Prop where
  picked : recipeChoices u.source.cursor u.source.path = some ([W],none)
  shape : IsUnary W.reads
  geometry : Nonempty (Geometry u W)

structure WitnessRoster {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (W : WitnessWanted) : Prop where
  picked : recipeChoices u.source.cursor u.source.path = some ([W.body],some W.guardQuery)
  shape : ∃ hs, guardSteps W.body.reads = some hs ∧ IsJoined hs W.body.reads
  geometry : Admitted u W

theorem allEigenRoster {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    {s : SortTy} {a : Fm} {side : Seq} {p : Pf}
    (head : u.source.cursor.proof = .allR s a side p) (W : Wanted) (picked : EigenPick u W) :
    EigenRoster u W := by
  have recipe := picked
  unfold EigenPick at recipe
  refine ⟨?_,?_,StockIndexedEigenGeometry.allGeometry u head W picked⟩
  · unfold recipeChoices
    rw [head]
    rw [head] at recipe
    simp [recipe,Option.bind_eq_bind]
  · have check := u.source.checked
    rw [head] at check recipe
    obtain ⟨_,parent,child⟩ := StockIndexedAuthoredEigen.allInput check
    rw [parent] at check
    unfold eigenRecipe at recipe
    rw [check] at recipe
    dsimp [Bind.bind,Option.bind] at recipe
    rw [child] at recipe
    dsimp [Bind.bind,Option.bind,Pure.pure] at recipe
    cases Option.some.inj recipe
    exact .cons trivial (.cons trivial (.cons trivial (.cons trivial .nil)))

theorem exEigenRoster {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    {s : SortTy} {a : Fm} {side : Seq} {p : Pf}
    (head : u.source.cursor.proof = .exL s a side p) (W : Wanted) (picked : EigenPick u W) :
    EigenRoster u W := by
  have recipe := picked
  unfold EigenPick at recipe
  refine ⟨?_,?_,StockIndexedEigenGeometry.exGeometry u head W picked⟩
  · unfold recipeChoices
    rw [head]
    rw [head] at recipe
    simp [recipe,Option.bind_eq_bind]
  · have check := u.source.checked
    rw [head] at check recipe
    obtain ⟨_,parent,child⟩ := StockIndexedAuthoredEigen.exInput check
    rw [parent] at check
    unfold eigenRecipe at recipe
    rw [check] at recipe
    dsimp [Bind.bind,Option.bind] at recipe
    rw [child] at recipe
    dsimp [Bind.bind,Option.bind,Pure.pure] at recipe
    cases Option.some.inj recipe
    exact .cons trivial (.cons trivial (.cons trivial (.cons trivial .nil)))

theorem allWitnessRoster {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (hk : 1 < k)
    {s : SortTy} {a : Fm} {w : Tm} {p : Pf}
    (head : u.source.cursor.proof = .allL s a w p) (W : WitnessWanted) (picked : WitnessPick u W) :
    WitnessRoster u W := by
  have recipe := picked
  unfold WitnessPick at recipe
  refine ⟨?_,?_,StockIndexedWitnessGeometry.allWitnessGeometry u hk head W picked⟩
  · unfold recipeChoices
    rw [head]
    rw [head] at recipe
    simp [recipe,Option.bind_eq_bind]
  · have check := u.source.checked
    rw [head] at check recipe
    obtain ⟨_,L,D,parent,child⟩ := StockIndexedAuthoredWitness.allInput check
    rw [parent] at check
    unfold specializes at recipe
    rw [check] at recipe
    dsimp [Bind.bind,Option.bind] at recipe
    rw [child] at recipe
    dsimp [Bind.bind,Option.bind,Pure.pure] at recipe
    cases Option.some.inj recipe
    exact ⟨_,rfl,.shared trivial (.shared trivial (.fork .nil (.cons trivial .nil)))⟩

theorem exWitnessRoster {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (hk : 1 < k)
    {s : SortTy} {a : Fm} {w : Tm} {p : Pf}
    (head : u.source.cursor.proof = .exR s a w p) (W : WitnessWanted) (picked : WitnessPick u W) :
    WitnessRoster u W := by
  have recipe := picked
  unfold WitnessPick at recipe
  refine ⟨?_,?_,StockIndexedWitnessGeometry.exWitnessGeometry u hk head W picked⟩
  · unfold recipeChoices
    rw [head]
    rw [head] at recipe
    simp [recipe,Option.bind_eq_bind]
  · have check := u.source.checked
    rw [head] at check recipe
    obtain ⟨_,L,D,parent,child⟩ := StockIndexedAuthoredWitness.exInput check
    rw [parent] at check
    unfold specializes at recipe
    rw [check] at recipe
    dsimp [Bind.bind,Option.bind] at recipe
    rw [child] at recipe
    dsimp [Bind.bind,Option.bind,Pure.pure] at recipe
    cases Option.some.inj recipe
    exact ⟨_,rfl,.shared trivial (.shared trivial (.shared trivial (.fork .nil .nil)))⟩

theorem WitnessRoster.guardProof {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    {W : WitnessWanted} (x : WitnessRoster u W) :
    ∃ hs, guardSteps W.body.reads = some hs ∧
      IsJoined hs W.body.reads ∧
      StockLazyUnifiedPreparation.WalkOK k (StockIndexedCutTree.bracket F) hs W.guardQuery.goal := by
  obtain ⟨hs,one,fork⟩ := x.shape
  obtain ⟨hs',one',walk⟩ := x.geometry.guard
  rw [one] at one'
  exact ⟨hs,one,fork,(Option.some.inj one').symm ▸ walk⟩

#print axioms allEigenRoster
#print axioms exEigenRoster
#print axioms allWitnessRoster
#print axioms exWitnessRoster
#print axioms WitnessRoster.guardProof
end StockIndexedQuantifierRoster
