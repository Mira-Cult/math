import SourceProofTransport.Lazy.StockLazyUnifiedPlain
import SourceProofTransport.Lazy.StockLazyUnifiedAuthored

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


theorem prepareImpR {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {p : Pf} 
    (own : h.source.cursor.proof = .impR p) :
    ∃ x : Wanted, recipeChoices h.source.cursor h.source.path = some ([x],none) ∧ Nonempty (Geometry h x) ∧
      ∃ K A B Z, x.reads = [⟨.notF K,some (physical h.source.cursor.ctx h.source.header 0 (.old .right 0))⟩,
        ⟨.andT A B,some 0⟩,⟨.notT Z,some 1⟩] := by
  let c := h.source.cursor.ctx
  let ν := nominal h.source.cursor.binders
  have accepted : infer c (.impR p) = some h.source.header := by
    have old := h.source.checked
    rw [own] at old
    exact old

  cases kh : infer c p with
  | none => simp [infer,kh] at accepted
  | some child =>
    cases child with
    | mk ant suc =>
      cases ant with
      | nil => cases suc <;> simp [infer,kh] at accepted
      | cons A L =>
        cases suc with
        | nil => simp [infer,kh] at accepted
        | cons a D =>
          let current : Fm := .imp A a
          let result := a
          let kid : Seq := ⟨A::L,a::D⟩
          let head : StockLogicalBase.Head := .impR
          have e : h.source.header = ⟨L,current::D⟩ :=
            (Option.some.inj (by simpa [infer,kh,current] using accepted)).symm
          let K : E := .conj (form ν A) (.neg (form ν a))
          let lhs := .introduced 1 :: older .left 0 L.length
          let rows : Br := [neg (form ν a),pos (form ν A),pos (.neg (form ν a)),pos K]
          let ops : List Hop :=
            [⟨.notF K,some (physical c h.source.header 0 (.old .right 0))⟩,
              ⟨.andT (form ν A) (.neg (form ν a)),some 0⟩,⟨.notT (form ν a),some 1⟩]
          have firstAt := rightSlot (c:=c) (q:=h.source.header) ν [] (i:=0) (a:=current) (by rw [e]; rfl)
          have leftHead := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header rows
            (i:=1) (m:=pos (form ν A)) rfl
    
          let arc : Arc := ⟨0,[0,0,0],rows,lhs,.introduced 0 :: older .right 1 D.length⟩
          let x : Wanted := wantPlain (scopeFrame h.source.cursor) c h.source.path h.source.cursor.targetPath
            h.source.header kid p head arc ops
          have walk : WalkOK k (canonical h) ops (arc.added ++ canonical h) :=
            .step firstAt rfl (.step rfl rfl (.step rfl rfl .done))
          have move : moveWith (fun _ => some h.source.header) h.source.cursor arc.arm =
              some ⟨c,h.source.cursor.sourcePath++[arc.arm],h.source.cursor.targetPath++arc.thinPath++[0],
                p,h.source.cursor.binders⟩ := by simp [moveWith,own,arc,c]
          have leftTail := StockIndexedFormulaIncidence.oldLeft (ν:=ν) (ν':=ν) c h.source.header rows 0 L
            (by intro j a' seen; exact ⟨a',by simpa only [e,Nat.zero_add] using seen,rfl⟩)
          have rightTail := StockIndexedFormulaIncidence.oldRight (ν:=ν) (ν':=ν) c h.source.header rows 1 D
            (by
              intro j a' seen
              refine ⟨a',?_,rfl⟩
              rw [e]
              change (current::D)[1+j]? = some a'
              rw [Nat.add_comm]
              exact seen)
          have rightHead := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header rows
            (i:=0) (m:=neg (form ν result)) rfl
          have geom : Nonempty (Geometry h x) :=
            plainGeometry h head arc ops p kid kh move walk (.cons leftHead leftTail) (.cons rightHead rightTail)
          refine ⟨x,?_,geom,K,form ν A,.neg (form ν a),form ν a,rfl⟩
          unfold recipeChoices
          simp only [own,StockCanonicalArcAll.logical,show infer h.source.cursor.ctx (.impR p) = some h.source.header from accepted,
            show infer h.source.cursor.ctx p = some kid from kh,Option.bind_eq_bind,Option.bind_some]
          simp [x,ops,arc,rows,lhs,current,head,kid,e,ν,c,StockCanonicalArcAll.canonical,scopeFrame,K]
  

theorem prepareOrR1 {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {p : Pf} {b : Fm}
    (own : h.source.cursor.proof = .orR1 b p) :
    ∃ x : Wanted, recipeChoices h.source.cursor h.source.path = some ([x],none) ∧ Nonempty (Geometry h x) ∧
      ∃ K A B Z, x.reads = [⟨.notF K,some (physical h.source.cursor.ctx h.source.header 0 (.old .right 0))⟩,
        ⟨.andT A B,some 0⟩,⟨.notT Z,some 0⟩] := by
  let c := h.source.cursor.ctx
  let ν := nominal h.source.cursor.binders
  have accepted : infer c (.orR1 b p) = some h.source.header := by
    have old := h.source.checked
    rw [own] at old
    exact old
  have admitted : b.wf c = true := by unfold infer at accepted; split at accepted <;> first | assumption | contradiction
  cases kh : infer c p with
  | none => simp [infer,admitted,kh] at accepted
  | some child =>
    cases child with
    | mk L suc =>
      cases suc with
      | nil => simp [infer,admitted,kh] at accepted
      | cons a D =>
        let current : Fm := .or a b
        let result := a
        let kid : Seq := ⟨L,a::D⟩
        let head : StockLogicalBase.Head := .orR1
        have e : h.source.header = ⟨L,current::D⟩ :=
          (Option.some.inj (by simpa [infer,admitted,kh,current] using accepted)).symm
        let K : E := .conj (.neg (form ν a)) (.neg (form ν b))
        let lhs := older .left 0 L.length
        let rows : Br := [neg (form ν a),pos (.neg (form ν a)),pos (.neg (form ν b)),pos K]
        let ops : List Hop :=
          [⟨.notF K,some (physical c h.source.header 0 (.old .right 0))⟩,
            ⟨.andT (.neg (form ν a)) (.neg (form ν b)),some 0⟩,⟨.notT (form ν a),some 0⟩]
        have firstAt := rightSlot (c:=c) (q:=h.source.header) ν [] (i:=0) (a:=current) (by rw [e]; rfl)


        let arc : Arc := ⟨0,[0,0,0],rows,lhs,.introduced 0 :: older .right 1 D.length⟩
        let x : Wanted := wantPlain (scopeFrame h.source.cursor) c h.source.path h.source.cursor.targetPath
          h.source.header kid p head arc ops
        have walk : WalkOK k (canonical h) ops (arc.added ++ canonical h) :=
          .step firstAt rfl (.step rfl rfl (.step rfl rfl .done))
        have move : moveWith (fun _ => some h.source.header) h.source.cursor arc.arm =
            some ⟨c,h.source.cursor.sourcePath++[arc.arm],h.source.cursor.targetPath++arc.thinPath++[0],
              p,h.source.cursor.binders⟩ := by simp [moveWith,own,arc,c]
        have leftTail := StockIndexedFormulaIncidence.oldLeft (ν:=ν) (ν':=ν) c h.source.header rows 0 L
          (by intro j a' seen; exact ⟨a',by simpa only [e,Nat.zero_add] using seen,rfl⟩)
        have rightTail := StockIndexedFormulaIncidence.oldRight (ν:=ν) (ν':=ν) c h.source.header rows 1 D
          (by
            intro j a' seen
            refine ⟨a',?_,rfl⟩
            rw [e]
            change (current::D)[1+j]? = some a'
            rw [Nat.add_comm]
            exact seen)
        have rightHead := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header rows
          (i:=0) (m:=neg (form ν result)) rfl
        have geom : Nonempty (Geometry h x) :=
          plainGeometry h head arc ops p kid kh move walk leftTail (.cons rightHead rightTail)
        refine ⟨x,?_,geom,K,.neg (form ν a),.neg (form ν b),form ν a,rfl⟩
        unfold recipeChoices
        simp only [own,StockCanonicalArc.orInjectRecipe,show infer h.source.cursor.ctx (.orR1 b p) = some h.source.header from accepted,
          show infer h.source.cursor.ctx p = some kid from kh,Option.bind_eq_bind,Option.bind_some]
        simp [x,ops,arc,rows,lhs,current,head,kid,e,ν,c,scopeFrame,K,StockLogicalBase.keepL]


theorem prepareOrR2 {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {p : Pf} {b : Fm}
    (own : h.source.cursor.proof = .orR2 b p) :
    ∃ x : Wanted, recipeChoices h.source.cursor h.source.path = some ([x],none) ∧ Nonempty (Geometry h x) ∧
      ∃ K A B Z, x.reads = [⟨.notF K,some (physical h.source.cursor.ctx h.source.header 0 (.old .right 0))⟩,
        ⟨.andT A B,some 0⟩,⟨.notT Z,some 1⟩] := by
  let c := h.source.cursor.ctx
  let ν := nominal h.source.cursor.binders
  have accepted : infer c (.orR2 b p) = some h.source.header := by
    have old := h.source.checked
    rw [own] at old
    exact old
  have admitted : b.wf c = true := by unfold infer at accepted; split at accepted <;> first | assumption | contradiction
  cases kh : infer c p with
  | none => simp [infer,admitted,kh] at accepted
  | some child =>
    cases child with
    | mk L suc =>
      cases suc with
      | nil => simp [infer,admitted,kh] at accepted
      | cons a D =>
        let current : Fm := .or b a
        let result := a
        let kid : Seq := ⟨L,a::D⟩
        let head : StockLogicalBase.Head := .orR2
        have e : h.source.header = ⟨L,current::D⟩ :=
          (Option.some.inj (by simpa [infer,admitted,kh,current] using accepted)).symm
        let K : E := .conj (.neg (form ν b)) (.neg (form ν a))
        let lhs := older .left 0 L.length
        let rows : Br := [neg (form ν a),pos (.neg (form ν b)),pos (.neg (form ν a)),pos K]
        let ops : List Hop :=
          [⟨.notF K,some (physical c h.source.header 0 (.old .right 0))⟩,
            ⟨.andT (.neg (form ν b)) (.neg (form ν a)),some 0⟩,⟨.notT (form ν a),some 1⟩]
        have firstAt := rightSlot (c:=c) (q:=h.source.header) ν [] (i:=0) (a:=current) (by rw [e]; rfl)


        let arc : Arc := ⟨0,[0,0,0],rows,lhs,.introduced 0 :: older .right 1 D.length⟩
        let x : Wanted := wantPlain (scopeFrame h.source.cursor) c h.source.path h.source.cursor.targetPath
          h.source.header kid p head arc ops
        have walk : WalkOK k (canonical h) ops (arc.added ++ canonical h) :=
          .step firstAt rfl (.step rfl rfl (.step rfl rfl .done))
        have move : moveWith (fun _ => some h.source.header) h.source.cursor arc.arm =
            some ⟨c,h.source.cursor.sourcePath++[arc.arm],h.source.cursor.targetPath++arc.thinPath++[0],
              p,h.source.cursor.binders⟩ := by simp [moveWith,own,arc,c]
        have leftTail := StockIndexedFormulaIncidence.oldLeft (ν:=ν) (ν':=ν) c h.source.header rows 0 L
          (by intro j a' seen; exact ⟨a',by simpa only [e,Nat.zero_add] using seen,rfl⟩)
        have rightTail := StockIndexedFormulaIncidence.oldRight (ν:=ν) (ν':=ν) c h.source.header rows 1 D
          (by
            intro j a' seen
            refine ⟨a',?_,rfl⟩
            rw [e]
            change (current::D)[1+j]? = some a'
            rw [Nat.add_comm]
            exact seen)
        have rightHead := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header rows
          (i:=0) (m:=neg (form ν result)) rfl
        have geom : Nonempty (Geometry h x) :=
          plainGeometry h head arc ops p kid kh move walk leftTail (.cons rightHead rightTail)
        refine ⟨x,?_,geom,K,.neg (form ν b),.neg (form ν a),form ν a,rfl⟩
        unfold recipeChoices
        simp only [own,StockCanonicalArc.orInjectRecipe,show infer h.source.cursor.ctx (.orR2 b p) = some h.source.header from accepted,
          show infer h.source.cursor.ctx p = some kid from kh,Option.bind_eq_bind,Option.bind_some]
        simp [x,ops,arc,rows,lhs,current,head,kid,e,ν,c,scopeFrame,K,StockLogicalBase.keepL]
end StockLazyUnifiedPreparation
