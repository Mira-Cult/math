import SourceProofTransport.Lazy.StockLazyUnifiedPlain
import SourceProofTransport.Lazy.StockLazyUnifiedAuthored
import SourceProofTransport.Lazy.StockLazyUnifiedPreparationRoster

set_option warningAsError true

namespace StockLazyUnifiedPreparation
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor nominal moveWith)
open StockLazyShellLocal (Handle hdr)
open StockLazyLogicalPlan (scopeFrame recipeChoices)
open StockCanonicalArc (Hop Wanted wantPlain incidence RowsAt)
open StockLogicalBase (Arc older physical)
open StockIndexedFormulaIncidence (AtFormula Match)
open StockLazyUnifiedFront

/-- One arbitrary non-eigen example fully closes the static Geometry
contract including exact old and inserted source occurrences. -/
theorem prepareNegR {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {p : Pf}
    (own : h.source.cursor.proof = .negR p) :
    ∃ x : Wanted,
      recipeChoices h.source.cursor h.source.path = some ([x],none) ∧
      Nonempty (Geometry h x) ∧ (∃ z, x.reads = [⟨.notF z,
        some (physical h.source.cursor.ctx h.source.header 0 (.old .right 0))⟩]) := by
  let c := h.source.cursor.ctx
  let ν := nominal h.source.cursor.binders
  have accepted : infer c (.negR p) = some h.source.header := by
    have old := h.source.checked
    rw [own] at old
    exact old
  cases kh : infer c p with
  | none => simp [infer,kh] at accepted
  | some q =>
    cases q with
    | mk ga de =>
      cases ga with
      | nil => simp [infer,kh] at accepted
      | cons a L =>
        have e : h.source.header = ⟨L,.neg a :: de⟩ :=
          (Option.some.inj (by simpa [infer,kh] using accepted)).symm
        let row := pos (form ν a)
        let arc : Arc := ⟨0,[0],[row],.introduced 0 :: older .left 0 L.length,older .right 1 de.length⟩
        let ops : List Hop := [⟨.notF (form ν a),some (physical c h.source.header 0 (.old .right 0))⟩]
        let x : Wanted := wantPlain (scopeFrame h.source.cursor) c h.source.path h.source.cursor.targetPath
          h.source.header ⟨a::L,de⟩ p .negR arc ops
        have firstAt := rightSlot (c:=c) (q:=h.source.header) ν [] (i:=0) (a:=.neg a) (by rw [e]; rfl)
        have walks : WalkOK k (canonical h) ops (arc.added ++ canonical h) := .step firstAt rfl .done
        have stepMove : moveWith (fun _ => some h.source.header) h.source.cursor arc.arm =
            some ⟨c,h.source.cursor.sourcePath++[arc.arm],h.source.cursor.targetPath++arc.thinPath++[0],
              p,h.source.cursor.binders⟩ := by simp [moveWith,own,arc,c]
        have lhsTail := StockIndexedFormulaIncidence.oldLeft (ν:=ν) (ν':=ν) c h.source.header [row] 0 L
          (by intro i a' seen; exact ⟨a',by simpa only [e,Nat.zero_add] using seen,rfl⟩)
        have lhsHead := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header [row]
          (i:=0) (m:=row) rfl
        have rhs := StockIndexedFormulaIncidence.oldRight (ν:=ν) (ν':=ν) c h.source.header [row] 1 de
          (by
            intro i a' seen
            refine ⟨a',?_,rfl⟩
            rw [e]
            change ((.neg a : Fm)::de)[1+i]? = some a'
            rw [Nat.add_comm]
            exact seen)
        have geometry : Nonempty (Geometry h x) :=
          plainGeometry h .negR arc ops p ⟨a::L,de⟩ kh stepMove walks (.cons lhsHead lhsTail) rhs
        refine ⟨x,?_,geometry,form ν a,rfl⟩
        unfold recipeChoices
        simp only [own,StockCanonicalArcAll.logical,show infer h.source.cursor.ctx (.negR p) = some h.source.header from accepted,
          show infer h.source.cursor.ctx p = some ⟨a::L,de⟩ from kh,Option.bind_eq_bind,Option.bind_some]
        simp [x,ops,arc,row,e,ν,c,StockCanonicalArcAll.canonical,scopeFrame]

theorem arbitraryNegR {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {p : Pf}
    (own : h.source.cursor.proof = .negR p) :
    ∃ head, StockLazyLogicalPlan.prepare h = some head ∧ head.arcs.length = 1 ∧ head.guard = none := by
  obtain ⟨x,code,g,_⟩ := prepareNegR h own
  obtain ⟨head,atHead,arcs,noGuard⟩ := prepareTotal h code
    (by
      intro w hw
      have eq : w=x := by simpa only [List.mem_singleton] using hw
      rw [eq]
      exact g)
  exact ⟨head,atHead,arcs ▸ rfl,noGuard⟩

#print axioms arbitraryNegR
end StockLazyUnifiedPreparation
