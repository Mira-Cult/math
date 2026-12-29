import SourceProofTransport.Indexed.StockIndexedQuantifierRoster
import SourceProofTransport.Lazy.StockLazyUnifiedPlanReady

set_option warningAsError true

namespace StockLazyUnifiedPreparation
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedFront StockLazyUnifiedCommand
open StockCanonicalArc (Wanted eigenRecipe)
open StockCanonicalArcAll (WitnessWanted specializes)
open StockIndexedQuantifierRoster


theorem picked_allR {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    {s : SortTy} {a : Fm} {side : Seq} {p : Pf}
    (head : u.source.cursor.proof = .allR s a side p) :
    ∃ W : Wanted, EigenPick u W := by
  have check := u.source.checked
  rw [head] at check
  obtain ⟨_,parent,child⟩ := StockIndexedAuthoredEigen.allInput check
  rw [parent] at check
  unfold EigenPick
  rw [head]
  unfold eigenRecipe
  rw [check]
  dsimp [Bind.bind,Option.bind]
  rw [child]
  dsimp [Bind.bind,Option.bind,Pure.pure]
  exact ⟨_,rfl⟩

theorem compiled_allR {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
     {s : SortTy} {a : Fm} {side : Seq} {p : Pf}
    (head : u.source.cursor.proof = .allR s a side p) :
    ∃ i : Instr (Code R k) k F, selectPlan u = some (.rule i) := by
  obtain ⟨W,pick⟩ := picked_allR u head
  have roster := allEigenRoster u head W pick
  exact compiledUnary u W roster.picked roster.geometry roster.shape


theorem picked_exL {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    {s : SortTy} {a : Fm} {side : Seq} {p : Pf}
    (head : u.source.cursor.proof = .exL s a side p) :
    ∃ W : Wanted, EigenPick u W := by
  have check := u.source.checked
  rw [head] at check
  obtain ⟨_,parent,child⟩ := StockIndexedAuthoredEigen.exInput check
  rw [parent] at check
  unfold EigenPick
  rw [head]
  unfold eigenRecipe
  rw [check]
  dsimp [Bind.bind,Option.bind]
  rw [child]
  dsimp [Bind.bind,Option.bind,Pure.pure]
  exact ⟨_,rfl⟩

theorem compiled_exL {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
     {s : SortTy} {a : Fm} {side : Seq} {p : Pf}
    (head : u.source.cursor.proof = .exL s a side p) :
    ∃ i : Instr (Code R k) k F, selectPlan u = some (.rule i) := by
  obtain ⟨W,pick⟩ := picked_exL u head
  have roster := exEigenRoster u head W pick
  exact compiledUnary u W roster.picked roster.geometry roster.shape


theorem picked_allL {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    {s : SortTy} {a : Fm} {w : Tm} {p : Pf}
    (head : u.source.cursor.proof = .allL s a w p) :
    ∃ W : WitnessWanted, WitnessPick u W := by
  have check := u.source.checked
  rw [head] at check
  obtain ⟨_,L,D,parent,child⟩ := StockIndexedAuthoredWitness.allInput check
  rw [parent] at check
  unfold WitnessPick
  rw [head]
  unfold specializes
  rw [check]
  dsimp [Bind.bind,Option.bind]
  rw [child]
  dsimp [Bind.bind,Option.bind,Pure.pure]
  exact ⟨_,rfl⟩

theorem compiled_allL {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (hk : 1 < k) {s : SortTy} {a : Fm} {w : Tm} {p : Pf}
    (head : u.source.cursor.proof = .allL s a w p) :
    ∃ i : Instr (Code R k) k F, selectPlan u = some (.rule i) := by
  obtain ⟨W,pick⟩ := picked_allL u head
  have roster := allWitnessRoster u hk head W pick
  obtain ⟨hs,piece,shape,walk⟩ := roster.guardProof
  obtain ⟨planned,actual,one,owned⟩ := prepareTotal u roster.picked
    (by intro y h; have e := List.mem_singleton.mp h; rw [e]; exact roster.geometry.body)
  obtain ⟨g,actG,trace,_⟩ := guardTotal u planned W.body W.guardQuery one owned hs piece walk
  exact compiledGuard u planned W.body actual one W.guardQuery owned g actG (trace.symm ▸ shape)


theorem picked_exR {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    {s : SortTy} {a : Fm} {w : Tm} {p : Pf}
    (head : u.source.cursor.proof = .exR s a w p) :
    ∃ W : WitnessWanted, WitnessPick u W := by
  have check := u.source.checked
  rw [head] at check
  obtain ⟨_,L,D,parent,child⟩ := StockIndexedAuthoredWitness.exInput check
  rw [parent] at check
  unfold WitnessPick
  rw [head]
  unfold specializes
  rw [check]
  dsimp [Bind.bind,Option.bind]
  rw [child]
  dsimp [Bind.bind,Option.bind,Pure.pure]
  exact ⟨_,rfl⟩

theorem compiled_exR {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (hk : 1 < k) {s : SortTy} {a : Fm} {w : Tm} {p : Pf}
    (head : u.source.cursor.proof = .exR s a w p) :
    ∃ i : Instr (Code R k) k F, selectPlan u = some (.rule i) := by
  obtain ⟨W,pick⟩ := picked_exR u head
  have roster := exWitnessRoster u hk head W pick
  obtain ⟨hs,piece,shape,walk⟩ := roster.guardProof
  obtain ⟨planned,actual,one,owned⟩ := prepareTotal u roster.picked
    (by intro y h; have e := List.mem_singleton.mp h; rw [e]; exact roster.geometry.body)
  obtain ⟨g,actG,trace,_⟩ := guardTotal u planned W.body W.guardQuery one owned hs piece walk
  exact compiledGuard u planned W.body actual one W.guardQuery owned g actG (trace.symm ▸ shape)

#print axioms compiled_allR
#print axioms compiled_exL
#print axioms compiled_allL
#print axioms compiled_exR
end StockLazyUnifiedPreparation
