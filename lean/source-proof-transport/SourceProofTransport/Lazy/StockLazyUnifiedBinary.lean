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


theorem prepareImpLFrom {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {l r : Pf}
    {a b : Fm} {Γ Δ : List Fm}
    (own : h.source.cursor.proof = .impL l r)
    (parent : h.source.header = ⟨.imp a b::Γ,Δ⟩)
    (leftIn : infer h.source.cursor.ctx l = some ⟨Γ,a::Δ⟩)
    (rightIn : infer h.source.cursor.ctx r = some ⟨b::Γ,Δ⟩) :
    ∃ x y : Wanted, recipeChoices h.source.cursor h.source.path = some ([x,y],none) ∧
      Nonempty (Geometry h x) ∧ Nonempty (Geometry h y) ∧ IsJoined x.reads y.reads := by
  let c := h.source.cursor.ctx
  let ν := nominal h.source.cursor.binders
  let A := form ν a
  let B := form ν b
  let U := A
  let V := E.neg B
  let K := E.conj U V
  let rowsL : Br := [neg A,neg K]
  let rowsR : Br := [pos B,neg (.neg B),neg K]
  let lx : Arc := ⟨0,[0,0],rowsL,
      older .left 1 Γ.length,
      .introduced 0 :: older .right 0 Δ.length⟩
  let rx : Arc := ⟨1,[0,1,0],rowsR,.introduced 0 :: older .left 1 Γ.length,older .right 0 Δ.length⟩
  let common : Hop := ⟨.notT K,some (physical c h.source.header 0 (.old .left 0))⟩
  let ls : List Hop := [common,⟨.andF1 U V,some 0⟩]
  let rs : List Hop := [common,⟨.andF2 U V,some 0⟩,⟨.notF B,some 0⟩]
  let lw := wantPlain (scopeFrame h.source.cursor) c h.source.path h.source.cursor.targetPath
    h.source.header ⟨Γ,a::Δ⟩ l .impL lx ls
  let rw := wantPlain (scopeFrame h.source.cursor) c h.source.path h.source.cursor.targetPath
    h.source.header ⟨b::Γ,Δ⟩ r .impL rx rs
  have first := leftSlot (c:=c) (q:=h.source.header) ν [] (i:=0) (a:=.imp a b) (by rw [parent]; rfl)
  have lWalk : WalkOK k (canonical h) ls (lx.added ++ canonical h) :=
    .step first rfl (.step rfl rfl .done)
  have rWalk : WalkOK k (canonical h) rs (rx.added ++ canonical h) :=
    .step first rfl (.step rfl rfl (.step rfl rfl .done))
  have moveL : moveWith (fun _ => some h.source.header) h.source.cursor lx.arm =
      some ⟨c,h.source.cursor.sourcePath++[lx.arm],h.source.cursor.targetPath++lx.thinPath++[0],
        l,h.source.cursor.binders⟩ := by simp [moveWith,own,lx,c]
  have moveR : moveWith (fun _ => some h.source.header) h.source.cursor rx.arm =
      some ⟨c,h.source.cursor.sourcePath++[rx.arm],h.source.cursor.targetPath++rx.thinPath++[0],
        r,h.source.cursor.binders⟩ := by simp [moveWith,own,rx,c]
  have leftTail (fr : Br) := StockIndexedFormulaIncidence.oldLeft (ν:=ν) (ν':=ν) c h.source.header fr 1 Γ
    (by
      intro i x hit
      refine ⟨x,?_,rfl⟩
      rw [parent]
      change ((.imp a b : Fm)::Γ)[1+i]? = some x
      rw [Nat.add_comm]
      exact hit)
  have rightTail (fr : Br) := StockIndexedFormulaIncidence.oldRight (ν:=ν) (ν':=ν) c h.source.header fr 0 Δ
    (by intro i x hit; exact ⟨x,by simpa only [parent,Nat.zero_add] using hit,rfl⟩)
  have lIntroduced := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header rowsL
    (i:=0) (m:=neg A) rfl
  have rIntroduced := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header rowsR
    (i:=0) (m:=pos B) rfl
  have gl : Nonempty (Geometry h lw) :=
    plainGeometry h .impL lx ls l ⟨Γ,a::Δ⟩ leftIn moveL lWalk
      (leftTail rowsL) (.cons lIntroduced (rightTail rowsL))
  have gr : Nonempty (Geometry h rw) :=
    plainGeometry h .impL rx rs r ⟨b::Γ,Δ⟩ rightIn moveR rWalk
      (.cons rIntroduced (leftTail rowsR)) (rightTail rowsR)
  have main : infer c (.impL l r) = some h.source.header := by
    have accepted := h.source.checked
    rw [own] at accepted
    exact accepted
  refine ⟨lw,rw,?_,gl,gr,.shared trivial (.fork .nil (.cons trivial .nil))⟩
  unfold recipeChoices
  simp only [own,StockCanonicalArcAll.logical,show infer h.source.cursor.ctx (.impL l r) = some h.source.header from main,
    leftIn,rightIn,Option.bind_eq_bind,Option.bind_some]
  simp [lw,rw,ls,rs,lx,rx,rowsL,rowsR,A,B,U,V,K,c,ν,common,parent,StockCanonicalArcAll.canonical,scopeFrame,StockLogicalBase.keepR]


theorem prepareOrLFrom {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {l r : Pf}
    {a b : Fm} {Γ Δ : List Fm}
    (own : h.source.cursor.proof = .orL l r)
    (parent : h.source.header = ⟨.or a b::Γ,Δ⟩)
    (leftIn : infer h.source.cursor.ctx l = some ⟨a::Γ,Δ⟩)
    (rightIn : infer h.source.cursor.ctx r = some ⟨b::Γ,Δ⟩) :
    ∃ x y : Wanted, recipeChoices h.source.cursor h.source.path = some ([x,y],none) ∧
      Nonempty (Geometry h x) ∧ Nonempty (Geometry h y) ∧ IsJoined x.reads y.reads := by
  let c := h.source.cursor.ctx
  let ν := nominal h.source.cursor.binders
  let A := form ν a
  let B := form ν b
  let U : E := .neg A
  let V := E.neg B
  let K := E.conj U V
  let rowsL : Br := [pos A,neg (.neg A),neg K]
  let rowsR : Br := [pos B,neg (.neg B),neg K]
  let lx : Arc := ⟨0,[0,0,0],rowsL,
       .introduced 0 :: older .left 1 Γ.length,
      older .right 0 Δ.length⟩
  let rx : Arc := ⟨1,[0,1,0],rowsR,.introduced 0 :: older .left 1 Γ.length,older .right 0 Δ.length⟩
  let common : Hop := ⟨.notT K,some (physical c h.source.header 0 (.old .left 0))⟩
  let ls : List Hop := [common,⟨.andF1 U V,some 0⟩,⟨.notF A,some 0⟩]
  let rs : List Hop := [common,⟨.andF2 U V,some 0⟩,⟨.notF B,some 0⟩]
  let lw := wantPlain (scopeFrame h.source.cursor) c h.source.path h.source.cursor.targetPath
    h.source.header ⟨a::Γ,Δ⟩ l .orL lx ls
  let rw := wantPlain (scopeFrame h.source.cursor) c h.source.path h.source.cursor.targetPath
    h.source.header ⟨b::Γ,Δ⟩ r .orL rx rs
  have first := leftSlot (c:=c) (q:=h.source.header) ν [] (i:=0) (a:=.or a b) (by rw [parent]; rfl)
  have lWalk : WalkOK k (canonical h) ls (lx.added ++ canonical h) :=
    .step first rfl (.step rfl rfl (.step rfl rfl .done))
  have rWalk : WalkOK k (canonical h) rs (rx.added ++ canonical h) :=
    .step first rfl (.step rfl rfl (.step rfl rfl .done))
  have moveL : moveWith (fun _ => some h.source.header) h.source.cursor lx.arm =
      some ⟨c,h.source.cursor.sourcePath++[lx.arm],h.source.cursor.targetPath++lx.thinPath++[0],
        l,h.source.cursor.binders⟩ := by simp [moveWith,own,lx,c]
  have moveR : moveWith (fun _ => some h.source.header) h.source.cursor rx.arm =
      some ⟨c,h.source.cursor.sourcePath++[rx.arm],h.source.cursor.targetPath++rx.thinPath++[0],
        r,h.source.cursor.binders⟩ := by simp [moveWith,own,rx,c]
  have leftTail (fr : Br) := StockIndexedFormulaIncidence.oldLeft (ν:=ν) (ν':=ν) c h.source.header fr 1 Γ
    (by
      intro i x hit
      refine ⟨x,?_,rfl⟩
      rw [parent]
      change ((.or a b : Fm)::Γ)[1+i]? = some x
      rw [Nat.add_comm]
      exact hit)
  have rightTail (fr : Br) := StockIndexedFormulaIncidence.oldRight (ν:=ν) (ν':=ν) c h.source.header fr 0 Δ
    (by intro i x hit; exact ⟨x,by simpa only [parent,Nat.zero_add] using hit,rfl⟩)
  have lIntroduced := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header rowsL
    (i:=0) (m:=pos A) rfl
  have rIntroduced := StockIndexedFormulaIncidence.introduced (ν:=ν) c h.source.header rowsR
    (i:=0) (m:=pos B) rfl
  have gl : Nonempty (Geometry h lw) :=
    plainGeometry h .orL lx ls l ⟨a::Γ,Δ⟩ leftIn moveL lWalk
      (.cons lIntroduced (leftTail rowsL)) (rightTail rowsL)
  have gr : Nonempty (Geometry h rw) :=
    plainGeometry h .orL rx rs r ⟨b::Γ,Δ⟩ rightIn moveR rWalk
      (.cons rIntroduced (leftTail rowsR)) (rightTail rowsR)
  have main : infer c (.orL l r) = some h.source.header := by
    have accepted := h.source.checked
    rw [own] at accepted
    exact accepted
  refine ⟨lw,rw,?_,gl,gr,.shared trivial (.fork (.cons trivial .nil) (.cons trivial .nil))⟩
  unfold recipeChoices
  simp only [own,StockCanonicalArcAll.logical,show infer h.source.cursor.ctx (.orL l r) = some h.source.header from main,
    leftIn,rightIn,Option.bind_eq_bind,Option.bind_some]
  simp [lw,rw,ls,rs,lx,rx,rowsL,rowsR,A,B,U,V,K,c,ν,common,parent,StockCanonicalArcAll.canonical,scopeFrame,StockLogicalBase.keepR]

theorem prepareImpL {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {l r : Pf}
    (own : h.source.cursor.proof = .impL l r) :
    ∃ x y : Wanted, recipeChoices h.source.cursor h.source.path = some ([x,y],none) ∧
      Nonempty (Geometry h x) ∧ Nonempty (Geometry h y) ∧ IsJoined x.reads y.reads := by
  let c := h.source.cursor.ctx
  have accepted : infer c (.impL l r) = some h.source.header := by
    have a := h.source.checked
    rw [own] at a
    exact a
  cases ql : infer c l with
  | none => cases qr : infer c r <;> simp [infer,ql,qr] at accepted
  | some QL =>
    cases qr : infer c r with
    | none => simp [infer,ql,qr] at accepted
    | some QR =>
      rcases QL with ⟨L,x⟩
      rcases QR with ⟨y,Dr⟩
      cases x with
      | nil => cases y <;> simp [infer,ql,qr] at accepted
      | cons a D =>
        cases y with
        | nil => simp [infer,ql,qr] at accepted
        | cons b Lr =>
          simp only [infer,ql,qr] at accepted
          split at accepted
          · rename_i both
            have shared : L = Lr ∧ D = Dr := by
              simpa only [Bool.and_eq_true,decide_eq_true_eq] using both
            rcases shared with ⟨rfl,rfl⟩
            exact prepareImpLFrom h own (Option.some.inj accepted).symm ql qr
          · contradiction


theorem prepareOrL {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) {l r : Pf}
    (own : h.source.cursor.proof = .orL l r) :
    ∃ x y : Wanted, recipeChoices h.source.cursor h.source.path = some ([x,y],none) ∧
      Nonempty (Geometry h x) ∧ Nonempty (Geometry h y) ∧ IsJoined x.reads y.reads := by
  let c := h.source.cursor.ctx
  have accepted : infer c (.orL l r) = some h.source.header := by
    have a := h.source.checked
    rw [own] at a
    exact a
  cases ql : infer c l with
  | none => cases qr : infer c r <;> simp [infer,ql,qr] at accepted
  | some QL =>
    cases qr : infer c r with
    | none => simp [infer,ql,qr] at accepted
    | some QR =>
      rcases QL with ⟨x,D⟩
      rcases QR with ⟨y,Dr⟩
      cases x with
      | nil => cases y <;> simp [infer,ql,qr] at accepted
      | cons a L =>
        cases y with
        | nil => simp [infer,ql,qr] at accepted
        | cons b Lr =>
          simp only [infer,ql,qr] at accepted
          split at accepted
          · rename_i both
            have shared : L = Lr ∧ D = Dr := by
              simpa only [Bool.and_eq_true,decide_eq_true_eq] using both
            rcases shared with ⟨rfl,rfl⟩
            exact prepareOrLFrom h own (Option.some.inj accepted).symm ql qr
          · contradiction

#print axioms prepareImpL
#print axioms prepareOrL
end StockLazyUnifiedPreparation
