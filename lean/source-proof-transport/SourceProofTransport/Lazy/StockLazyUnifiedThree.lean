import SourceProofTransport.Lazy.StockLazyUnifiedPlain
import SourceProofTransport.Lazy.StockLazyUnifiedAuthored
import SourceProofTransport.Lazy.StockLazyUnifiedPreparationShape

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


theorem prepareNegL {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {p : Pf} 
    (own : h.source.cursor.proof = .negL p) :
    ∃ x : Wanted, recipeChoices h.source.cursor h.source.path = some ([x],none) ∧ Nonempty (Geometry h x) ∧ IsUnary x.reads := by
  let c := h.source.cursor.ctx
  let ν := nominal h.source.cursor.binders
  have accepted : infer c (.negL p) = some h.source.header := by
    have old := h.source.checked
    rw [own] at old
    exact old

  cases kh : infer c p with
  | none => simp [infer,kh] at accepted
  | some q =>
    cases q with
    | mk L ga =>
      cases ga with
      | nil => simp [infer,kh] at accepted
      | cons a de =>
        have e : h.source.header = ⟨.neg a::L,de⟩ :=
          (Option.some.inj (by simpa [infer,kh] using accepted)).symm
        let rows : Br := [neg (form ν a)]
        let arc : Arc := ⟨0,[0],rows,older .left 1 L.length,.introduced 0 :: older .right 0 de.length⟩
        let ops : List Hop := [⟨.notT (form ν a),some (physical c h.source.header 0 (.old .left 0))⟩]
        let x : Wanted := wantPlain (scopeFrame h.source.cursor) c h.source.path h.source.cursor.targetPath
          h.source.header ⟨L,a::de⟩ p .negL arc ops
        have firstAt := leftSlot (c:=c) (q:=h.source.header) ν [] (i:=0) (a:=(a.neg)) (by rw [e]; rfl)
        have walks : WalkOK k (canonical h) ops (arc.added ++ canonical h) := .step firstAt rfl .done
        have stepMove : moveWith (fun _ => some h.source.header) h.source.cursor arc.arm =
            some ⟨c,h.source.cursor.sourcePath++[arc.arm],h.source.cursor.targetPath++arc.thinPath++[0],
              p,h.source.cursor.binders⟩ := by simp [moveWith,own,arc,c]
        have left := StockIndexedFormulaIncidence.oldLeft (ν:=ν) (ν':=ν) c h.source.header rows 1 L
          (by
            intro i a' seen
            refine ⟨a',?_,rfl⟩
            rw [e]
            change ((a.neg)::L)[1+i]? = some a'
            rw [Nat.add_comm]
            exact seen)
        have ahead := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header rows
          (i:=0) (m:=neg (form ν a)) rfl
        have right := StockIndexedFormulaIncidence.oldRight (ν:=ν) (ν':=ν) c h.source.header rows 0 de
          (by intro i a' seen; exact ⟨a',by simpa only [e,Nat.zero_add] using seen,rfl⟩)
        have geo : Nonempty (Geometry h x) :=
          plainGeometry h .negL arc ops p ⟨L,a::de⟩ kh stepMove walks left (.cons ahead right)
        refine ⟨x,?_,geo,.cons trivial .nil⟩
        unfold recipeChoices
        simp only [own,StockCanonicalArcAll.logical,show infer h.source.cursor.ctx (.negL p) = some h.source.header from accepted,
          show infer h.source.cursor.ctx p = some ⟨L,a::de⟩ from kh,Option.bind_eq_bind,Option.bind_some]
        simp [x,ops,arc,rows,e,ν,c,StockCanonicalArcAll.canonical,scopeFrame]


theorem prepareAndL1 {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {p : Pf} {b : Fm}
    (own : h.source.cursor.proof = .andL1 b p) :
    ∃ x : Wanted, recipeChoices h.source.cursor h.source.path = some ([x],none) ∧ Nonempty (Geometry h x) ∧ IsUnary x.reads := by
  let c := h.source.cursor.ctx
  let ν := nominal h.source.cursor.binders
  have accepted : infer c (.andL1 b p) = some h.source.header := by
    have old := h.source.checked
    rw [own] at old
    exact old
  have admitted : b.wf c = true := by
    unfold infer at accepted
    split at accepted <;> first | assumption | contradiction
  cases kh : infer c p with
  | none => simp [infer,admitted,kh] at accepted
  | some q =>
    cases q with
    | mk ga de =>
      cases ga with
      | nil => simp [infer,admitted,kh] at accepted
      | cons a L =>
        have e : h.source.header = ⟨.and a b::L,de⟩ :=
          (Option.some.inj (by simpa [infer,admitted,kh] using accepted)).symm
        let rows : Br := [pos (form ν a),pos (form ν b)]
        let arc : Arc := ⟨0,[0],rows,.introduced 0 :: older .left 1 L.length,older .right 0 de.length⟩
        let ops : List Hop := [⟨.andT (form ν a) (form ν b),some (physical c h.source.header 0 (.old .left 0))⟩]
        let x : Wanted := wantPlain (scopeFrame h.source.cursor) c h.source.path h.source.cursor.targetPath
          h.source.header ⟨a::L,de⟩ p .andL1 arc ops
        have firstAt := leftSlot (c:=c) (q:=h.source.header) ν [] (i:=0) (a:=(.and a b)) (by rw [e]; rfl)
        have walks : WalkOK k (canonical h) ops (arc.added ++ canonical h) := .step firstAt rfl .done
        have stepMove : moveWith (fun _ => some h.source.header) h.source.cursor arc.arm =
            some ⟨c,h.source.cursor.sourcePath++[arc.arm],h.source.cursor.targetPath++arc.thinPath++[0],
              p,h.source.cursor.binders⟩ := by simp [moveWith,own,arc,c]
        have left := StockIndexedFormulaIncidence.oldLeft (ν:=ν) (ν':=ν) c h.source.header rows 1 L
          (by
            intro i a' seen
            refine ⟨a',?_,rfl⟩
            rw [e]
            change ((.and a b)::L)[1+i]? = some a'
            rw [Nat.add_comm]
            exact seen)
        have ahead := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header rows
          (i:=0) (m:=pos (form ν a)) rfl
        have right := StockIndexedFormulaIncidence.oldRight (ν:=ν) (ν':=ν) c h.source.header rows 0 de
          (by intro i a' seen; exact ⟨a',by simpa only [e,Nat.zero_add] using seen,rfl⟩)
        have geo : Nonempty (Geometry h x) :=
          plainGeometry h .andL1 arc ops p ⟨a::L,de⟩ kh stepMove walks (.cons ahead left) right
        refine ⟨x,?_,geo,.cons trivial .nil⟩
        unfold recipeChoices
        simp only [own,StockCanonicalArcAll.logical,show infer h.source.cursor.ctx (.andL1 b p) = some h.source.header from accepted,
          show infer h.source.cursor.ctx p = some ⟨a::L,de⟩ from kh,Option.bind_eq_bind,Option.bind_some]
        simp [x,ops,arc,rows,e,ν,c,StockCanonicalArcAll.canonical,scopeFrame,StockLogicalBase.keepR]


theorem prepareAndL2 {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {p : Pf} {b : Fm}
    (own : h.source.cursor.proof = .andL2 b p) :
    ∃ x : Wanted, recipeChoices h.source.cursor h.source.path = some ([x],none) ∧ Nonempty (Geometry h x) ∧ IsUnary x.reads := by
  let c := h.source.cursor.ctx
  let ν := nominal h.source.cursor.binders
  have accepted : infer c (.andL2 b p) = some h.source.header := by
    have old := h.source.checked
    rw [own] at old
    exact old
  have admitted : b.wf c = true := by
    unfold infer at accepted
    split at accepted <;> first | assumption | contradiction
  cases kh : infer c p with
  | none => simp [infer,admitted,kh] at accepted
  | some q =>
    cases q with
    | mk ga de =>
      cases ga with
      | nil => simp [infer,admitted,kh] at accepted
      | cons a L =>
        have e : h.source.header = ⟨.and b a::L,de⟩ :=
          (Option.some.inj (by simpa [infer,admitted,kh] using accepted)).symm
        let rows : Br := [pos (form ν b),pos (form ν a)]
        let arc : Arc := ⟨0,[0],rows,.introduced 1 :: older .left 1 L.length,older .right 0 de.length⟩
        let ops : List Hop := [⟨.andT (form ν b) (form ν a),some (physical c h.source.header 0 (.old .left 0))⟩]
        let x : Wanted := wantPlain (scopeFrame h.source.cursor) c h.source.path h.source.cursor.targetPath
          h.source.header ⟨a::L,de⟩ p .andL2 arc ops
        have firstAt := leftSlot (c:=c) (q:=h.source.header) ν [] (i:=0) (a:=(.and b a)) (by rw [e]; rfl)
        have walks : WalkOK k (canonical h) ops (arc.added ++ canonical h) := .step firstAt rfl .done
        have stepMove : moveWith (fun _ => some h.source.header) h.source.cursor arc.arm =
            some ⟨c,h.source.cursor.sourcePath++[arc.arm],h.source.cursor.targetPath++arc.thinPath++[0],
              p,h.source.cursor.binders⟩ := by simp [moveWith,own,arc,c]
        have left := StockIndexedFormulaIncidence.oldLeft (ν:=ν) (ν':=ν) c h.source.header rows 1 L
          (by
            intro i a' seen
            refine ⟨a',?_,rfl⟩
            rw [e]
            change ((.and b a)::L)[1+i]? = some a'
            rw [Nat.add_comm]
            exact seen)
        have ahead := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header rows
          (i:=1) (m:=pos (form ν a)) rfl
        have right := StockIndexedFormulaIncidence.oldRight (ν:=ν) (ν':=ν) c h.source.header rows 0 de
          (by intro i a' seen; exact ⟨a',by simpa only [e,Nat.zero_add] using seen,rfl⟩)
        have geo : Nonempty (Geometry h x) :=
          plainGeometry h .andL2 arc ops p ⟨a::L,de⟩ kh stepMove walks (.cons ahead left) right
        refine ⟨x,?_,geo,.cons trivial .nil⟩
        unfold recipeChoices
        simp only [own,StockCanonicalArcAll.logical,show infer h.source.cursor.ctx (.andL2 b p) = some h.source.header from accepted,
          show infer h.source.cursor.ctx p = some ⟨a::L,de⟩ from kh,Option.bind_eq_bind,Option.bind_some]
        simp [x,ops,arc,rows,e,ν,c,StockCanonicalArcAll.canonical,scopeFrame,StockLogicalBase.keepR]
end StockLazyUnifiedPreparation
