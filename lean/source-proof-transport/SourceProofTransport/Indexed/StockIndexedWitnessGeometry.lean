import SourceProofTransport.Indexed.StockIndexedAuthoredWitness
import SourceProofTransport.Indexed.StockIndexedEigenGeometry
import SourceProofTransport.Lazy.StockLazyUnifiedPreparationRoster

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedWitnessGeometry
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockIndexedCutTree (Frame)
open StockTheoryLeafEnvelope (Root Cursor nominal moveWith)
open StockLazyShellLocal (Handle)
open StockCanonicalArc (Wanted Hop)
open StockCanonicalArcAll (WitnessWanted specializes)
open StockLazyUnifiedPreparation (Geometry WalkOK)
open StockIndexedEigenGeometry (roofOf oldLeft0 oldRight0 finishGeometry)
open StockNominalShells (G B allBody exBody)
abbrev bracket := StockIndexedCutTree.bracket

private theorem allHas {c : Ctx} {s : SortTy} {a : Fm} {w : Tm} {p : Pf} {q : Seq}
    (ok : infer c (.allL s a w p) = some q) : w.has c s = true := by
  simp only [infer] at ok
  split at ok
  · rename_i wf
    exact (Bool.and_eq_true_iff.mp wf).2
  · contradiction

private theorem exHas {c : Ctx} {s : SortTy} {a : Fm} {w : Tm} {p : Pf} {q : Seq}
    (ok : infer c (.exR s a w p) = some q) : w.has c s = true := by
  simp only [infer] at ok
  split at ok
  · rename_i wf
    exact (Bool.and_eq_true_iff.mp wf).2
  · contradiction

structure Both (k : Nat) (roof : Br) (body : List Hop) (into : Br) (guard : Br) : Prop where
  bodyOK : WalkOK k roof body into
  guardOK : ∃ hs, StockLazyLogicalPlan.guardSteps body = some hs ∧ WalkOK k roof hs guard

def AllWitness (k : Nat) (ν : Names) (c : Ctx) (s : SortTy) (a : Fm) (w : Tm) (L D : List Fm) :=
  let q : Seq := ⟨.all s a::L,D⟩
  let C := roofOf ν c q
  let φ := form (enter ν s) a
  let t := obj ν w
  let g := G s t
  let b := B φ t
  let j := E.conj g (.neg b)
  Both k C
    [⟨.allT s.level (allBody s φ) t,some (StockLogicalBase.physical c q 0 (.old .left 0))⟩,
     ⟨.notT j,some 0⟩,⟨.andF2 g (.neg b),some 0⟩,⟨.notF b,some 0⟩]
    ([pos b,neg (.neg b),neg j,pos (.neg j)] ++ C)
    (neg g :: neg j :: pos (.neg j) :: C)

theorem allWitness (k : Nat) (ν : Names) (c : Ctx) (s : SortTy) (a : Fm) (w : Tm) (L D : List Fm)
    (typed : (obj ν w).kind k [] = some (.obj s.level)) :
    AllWitness k ν c s a w L D := by
  unfold AllWitness
  dsimp only
  constructor
  · refine .step ?_ (decide_eq_true typed) (.step ?_ rfl (.step ?_ rfl (.step ?_ rfl .done)))
    · exact oldLeft0 ν c (.all s a) L D
    all_goals rfl
  · refine ⟨_,rfl,.step ?_ (decide_eq_true typed) (.step ?_ rfl (.step ?_ rfl .done))⟩
    · exact oldLeft0 ν c (.all s a) L D
    all_goals rfl

def ExWitness (k : Nat) (ν : Names) (c : Ctx) (s : SortTy) (a : Fm) (w : Tm) (L D : List Fm) :=
  let q : Seq := ⟨L,.ex s a::D⟩
  let C := roofOf ν c q
  let φ := form (enter ν s) a
  let t := obj ν w
  let U := E.all s.level (.neg (exBody s φ))
  let g := G s t
  let b := B φ t
  let j := E.conj g b
  Both k C
    [⟨.notF U,some (StockLogicalBase.physical c q 0 (.old .right 0))⟩,
     ⟨.allT s.level (.neg (exBody s φ)) t,some 0⟩,⟨.notT j,some 0⟩,⟨.andF2 g b,some 0⟩]
    ([neg b,neg j,pos (.neg j),pos U] ++ C)
    (neg g :: neg j :: pos (.neg j) :: pos U :: C)

theorem exWitness (k : Nat) (ν : Names) (c : Ctx) (s : SortTy) (a : Fm) (w : Tm) (L D : List Fm)
    (typed : (obj ν w).kind k [] = some (.obj s.level)) :
    ExWitness k ν c s a w L D := by
  unfold ExWitness
  dsimp only
  constructor
  · refine .step ?_ rfl (.step ?_ (decide_eq_true typed) (.step ?_ rfl (.step ?_ rfl .done)))
    · exact oldRight0 ν c (.ex s a) L D
    all_goals rfl
  · refine ⟨_,rfl,.step ?_ rfl (.step ?_ (decide_eq_true typed) (.step ?_ rfl (.step ?_ rfl .done)))⟩
    · exact oldRight0 ν c (.ex s a) L D
    all_goals rfl

structure Admitted {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (W : WitnessWanted) : Prop where
  body : Nonempty (Geometry u W.body)
  guard : ∃ hs, StockLazyLogicalPlan.guardSteps W.body.reads = some hs ∧
    WalkOK k (bracket F) hs W.guardQuery.goal

theorem allWitnessGeometry {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (hk : 1 < k)
    {s : SortTy} {a : Fm} {w : Tm} {p : Pf} (head : u.source.cursor.proof = .allL s a w p)
    (W : WitnessWanted)
    (authored : specializes (StockLazyLogicalPlan.scopeFrame u.source.cursor) u.source.cursor.ctx
     u.source.path u.source.cursor.targetPath u.source.cursor.proof = some W) :
    Admitted u W := by
  have inc := StockIndexedAuthoredWitness.witnessAllHandle u head W authored
  have check := u.source.checked
  rw [head] at check authored
  have wt := allHas check
  obtain ⟨_,L,D,parent,child⟩ := StockIndexedAuthoredWitness.allInput check
  rw [parent] at check
  unfold specializes at authored
  rw [check] at authored
  dsimp [Bind.bind,Option.bind] at authored
  rw [child] at authored
  dsimp [Bind.bind,Option.bind,Pure.pure] at authored
  cases Option.some.inj authored
  let c := u.source.cursor
  let n : Cursor := ⟨c.ctx,c.sourcePath++[0],c.targetPath++[0,0,1,0,0],p,c.binders⟩
  have actual : moveWith (fun _ => some u.source.header) c 0 = some n := by
    simp [moveWith,c,head,n]
  have typed := StockLazyUnifiedPreparation.nominalWitness c.binders hk u.height wt
  have proof := allWitness k (nominal c.binders) c.ctx s a w L D typed
  have shape : bracket F = roofOf (nominal c.binders) c.ctx ⟨.all s a::L,D⟩ :=
    u.frame.trans (congrArg (roofOf (nominal c.binders) c.ctx) parent)
  refine ⟨?_,?_⟩
  · apply finishGeometry u _ _ n actual (by simp [n,c]) rfl rfl child u.height rfl inc
    change WalkOK k (bracket F) _ (_ ++ bracket F)
    rw [shape]
    exact proof.bodyOK
  · change ∃ hs, _ ∧ WalkOK k (bracket F) hs _
    rw [shape]
    exact proof.guardOK

theorem exWitnessGeometry {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (hk : 1 < k)
    {s : SortTy} {a : Fm} {w : Tm} {p : Pf} (head : u.source.cursor.proof = .exR s a w p)
    (W : WitnessWanted)
    (authored : specializes (StockLazyLogicalPlan.scopeFrame u.source.cursor) u.source.cursor.ctx
     u.source.path u.source.cursor.targetPath u.source.cursor.proof = some W) :
    Admitted u W := by
  have inc := StockIndexedAuthoredWitness.witnessExHandle u head W authored
  have check := u.source.checked
  rw [head] at check authored
  have wt := exHas check
  obtain ⟨_,L,D,parent,child⟩ := StockIndexedAuthoredWitness.exInput check
  rw [parent] at check
  unfold specializes at authored
  rw [check] at authored
  dsimp [Bind.bind,Option.bind] at authored
  rw [child] at authored
  dsimp [Bind.bind,Option.bind,Pure.pure] at authored
  cases Option.some.inj authored
  let c := u.source.cursor
  let n : Cursor := ⟨c.ctx,c.sourcePath++[0],c.targetPath++[0,0,0,1,0],p,c.binders⟩
  have actual : moveWith (fun _ => some u.source.header) c 0 = some n := by
    simp [moveWith,c,head,n]
  have typed := StockLazyUnifiedPreparation.nominalWitness c.binders hk u.height wt
  have proof := exWitness k (nominal c.binders) c.ctx s a w L D typed
  have shape : bracket F = roofOf (nominal c.binders) c.ctx ⟨L,.ex s a::D⟩ :=
    u.frame.trans (congrArg (roofOf (nominal c.binders) c.ctx) parent)
  refine ⟨?_,?_⟩
  · apply finishGeometry u _ _ n actual (by simp [n,c]) rfl rfl child u.height rfl inc
    change WalkOK k (bracket F) _ (_ ++ bracket F)
    rw [shape]
    exact proof.bodyOK
  · change ∃ hs, _ ∧ WalkOK k (bracket F) hs _
    rw [shape]
    exact proof.guardOK

theorem prepareCanonicalWitness {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (W : WitnessWanted)
    (fromSource : StockLazyLogicalPlan.recipeChoices u.source.cursor u.source.path = some ([W.body],some W.guardQuery))
    (shape : Admitted u W) :
    ∃ p, StockLazyLogicalPlan.prepare u = some p ∧ p.arcs = [W.body] ∧ p.guard = some W.guardQuery ∧
      ∃ g, p.guardAperture = some g ∧ g.source = W.guardQuery := by
  obtain ⟨p,entry,arcs,guard⟩ :=
    StockLazyUnifiedPreparation.prepareTotal u fromSource (fun W0 h => (List.mem_singleton.mp h).symm ▸ shape.body)
  obtain ⟨hs,opcode,walk⟩ := shape.guard
  obtain ⟨g,found,_,same⟩ := StockLazyUnifiedPreparation.guardTotal u p W.body W.guardQuery arcs guard hs opcode walk
  exact ⟨p,entry,arcs,guard,g,found,same⟩

#print axioms allWitnessGeometry
#print axioms exWitnessGeometry
#print axioms prepareCanonicalWitness
end StockIndexedWitnessGeometry
