import SourceProofTransport.Lazy.StockLazyUnifiedPreparation
import SourceProofTransport.Lazy.StockLazyUnifiedPreparationWell
import SourceProofTransport.Indexed.StockIndexedFormulaIncidence

set_option warningAsError true

namespace StockLazyUnifiedPreparation
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor nominal moveWith)
open StockLazyShellLocal (Handle hdr)
open StockLazyLogicalPlan (scopeFrame)
open StockCanonicalArc (Hop Wanted wantPlain incidence RowsAt)
open StockLogicalBase (Arc Head)
open StockIndexedFormulaIncidence (AtFormula Match)

abbrev canonical {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) :=
  StockNominalShells.bracket (nominal h.source.cursor.binders) h.source.cursor.ctx h.source.header

/-- Non-eigen roster assembly. Solver policy and the child material
are absent. The input consists precisely of the authored child move
and equality at each ordered formula slot. Guard rows are automatic. -/
theorem plainGeometry {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (H : Head) (arc : Arc) (ops : List Hop) (kid : Pf) (q : Seq)
    (checked : infer h.source.cursor.ctx kid = some q)
    (moved : moveWith (fun _ => some h.source.header) h.source.cursor arc.arm =
      some ⟨h.source.cursor.ctx,h.source.cursor.sourcePath ++ [arc.arm],
        h.source.cursor.targetPath ++ arc.thinPath ++ [0],kid,h.source.cursor.binders⟩)
    (walk : WalkOK k (canonical h) ops (arc.added ++ canonical h))
    (lhs : Match (AtFormula h.source.cursor.ctx h.source.header arc.added.length
      (arc.added ++ canonical h)) arc.lhs
        (q.ant.map fun u => pos (form (nominal h.source.cursor.binders) u)))
    (rhs : Match (AtFormula h.source.cursor.ctx h.source.header arc.added.length
      (arc.added ++ canonical h)) arc.rhs
        (q.suc.map fun u => neg (form (nominal h.source.cursor.binders) u))) :
    Nonempty (Geometry h (wantPlain (scopeFrame h.source.cursor) h.source.cursor.ctx
      h.source.path h.source.cursor.targetPath h.source.header q kid H arc ops)) := by
  let N := h.source.cursor
  let W := wantPlain (scopeFrame N) N.ctx h.source.path N.targetPath h.source.header q kid H arc ops
  let child : Cursor := ⟨N.ctx,N.sourcePath ++ [arc.arm],N.targetPath ++ arc.thinPath ++ [0],kid,N.binders⟩
  have roof : bracket F = canonical h := h.frame
  have guardRows := StockIndexedEigenRows.plainGuards (ν:=nominal N.binders) N.ctx arc.added
    (h.source.header.ant.map (fun a => pos (form (nominal N.binders) a)) ++
      h.source.header.suc.map (fun a => neg (form (nominal N.binders) a)))
  have fittedGuards : ∃ is, W.arc.guards.mapM (fun x =>
      StockCanonicalArc.guardIndex W.context W.arc.formArc.added.length x.origin) = some is ∧
      RowsAt (W.arc.formArc.added ++ canonical h) is (StockNominalShells.guardsAt W.inner.names W.innerCtx) := by
    simpa only [W,wantPlain,scopeFrame,canonical,StockNominalShells.bracket,List.append_assoc] using guardRows
  obtain ⟨slots,lookup,rows⟩ := StockIndexedFormulaIncidence.combine (W:=W) (C:=canonical h) rfl fittedGuards lhs rhs
  have actualRows : RowsAt (arc.added ++ bracket F) slots (StockNominalShells.bracket
      (nominal child.binders) child.ctx W.innerQ) := by
    rw [roof]
    exact rows
  have actualWalk : WalkOK k (bracket F) ops (arc.added ++ bracket F) := by simpa only [roof] using walk
  obtain ⟨⟨D,v⟩,_,destination⟩ := totalWalk (site:=h.source.path) (tag:=0) actualWalk
  have fit : RowsAt (bracket D) slots (StockNominalShells.bracket (nominal child.binders) child.ctx W.innerQ) :=
    destination.symm ▸ actualRows
  obtain ⟨⟨J,mp⟩,_,roofJ⟩ := totalPull fit
  have proofFrame : well k (StockNominalShells.bracket (nominal child.binders) child.ctx W.innerQ) = true := by
    rw [← roofJ]
    exact StockLazyShellLocal.wellPull mp (destination.symm ▸ walkWell actualWalk h.sorted)
  exact ⟨⟨actualWalk,child,moved,rfl,rfl,rfl,checked,h.height,
    slots,lookup,actualRows,proofFrame⟩⟩

#print axioms plainGeometry
end StockLazyUnifiedPreparation
