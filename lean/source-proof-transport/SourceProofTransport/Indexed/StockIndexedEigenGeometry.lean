import SourceProofTransport.Indexed.StockIndexedAuthoredEigen
import SourceProofTransport.Lazy.StockLazyUnifiedPreparationWell

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedEigenGeometry
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockIndexedCutTree (Frame)
open StockTheoryLeafEnvelope (Root Cursor nominal moveWith)
open StockLazyShellLocal (Handle)
open StockCanonicalArc (Wanted RowsAt incidence eigenRecipe)
open StockLazyUnifiedPreparation (Geometry WalkOK FocusOK totalWalk totalPull walkWell)
open StockNominalShells (G B allBody exBody)
abbrev roofOf := StockNominalShells.bracket
abbrev bracket := StockIndexedCutTree.bracket

theorem oldLeft0 (ν : Names) (c : Ctx) (a : Fm) (xs ys : List Fm) :
    (roofOf ν c ⟨a::xs,ys⟩)[StockLogicalBase.physical c ⟨a::xs,ys⟩ 0 (.old .left 0)]? =
      some (pos (form ν a)) := by
  simp only [StockLogicalBase.physical,Nat.zero_add,Nat.add_zero,roofOf,StockNominalShells.bracket,
    List.map_cons,List.append_assoc]
  rw [← StockIndexedFormulaIncidence.guardsLen ν c,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem oldRight0 (ν : Names) (c : Ctx) (a : Fm) (xs ys : List Fm) :
    (roofOf ν c ⟨xs,a::ys⟩)[StockLogicalBase.physical c ⟨xs,a::ys⟩ 0 (.old .right 0)]? =
      some (neg (form ν a)) := by
  simp only [StockLogicalBase.physical,Nat.zero_add,Nat.add_zero,roofOf,StockNominalShells.bracket,
    List.map_cons]
  rw [← StockIndexedFormulaIncidence.guardsLen ν c]
  have n : (StockNominalShells.guardsAt ν c ++ xs.map (fun a => pos (form ν a))).length =
      (StockNominalShells.guardsAt ν c).length + xs.length := by simp
  rw [← n,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

def AllWalk (k : Nat) (ν : Names) (c : Ctx) (a : Fm) (side : Seq) (s : SortTy) :=
  let q : Seq := ⟨side.ant,.all s a :: side.suc⟩
  let C := roofOf ν c q
  let φ := form (enter ν s) a
  let n := bound C
  let g := G s (.p s.level n)
  let b := B φ (.p s.level n)
  let j := E.conj g (.neg b)
  WalkOK k C
    [⟨.fresh s.level (allBody s φ) n,some (StockLogicalBase.physical c q 0 (.old .right 0))⟩,
     ⟨.notF j,some 0⟩,⟨.andT g (.neg b),some 0⟩,⟨.notT b,some 1⟩]
    ([neg b,pos g,pos (.neg b),pos j,neg (.neg j)] ++ C)

theorem allWalk (k : Nat) (ν : Names) (c : Ctx) (a : Fm) (side : Seq) (s : SortTy) :
    AllWalk k ν c a side s := by
  unfold AllWalk
  dsimp only
  refine .step ?_ ?_ (.step ?_ rfl (.step ?_ rfl (.step ?_ rfl .done)))
  · exact oldRight0 ν c (.all s a) side.ant side.suc
  · exact decide_eq_true (Nat.le_refl _)
  all_goals rfl

def ExWalk (k : Nat) (ν : Names) (c : Ctx) (a : Fm) (side : Seq) (s : SortTy) :=
  let q : Seq := ⟨.ex s a :: side.ant,side.suc⟩
  let C := roofOf ν c q
  let φ := form (enter ν s) a
  let U := E.all s.level (.neg (exBody s φ))
  let n := bound (neg U :: C)
  let g := G s (.p s.level n)
  let b := B φ (.p s.level n)
  let j := E.conj g b
  WalkOK k C
    [⟨.notT U,some (StockLogicalBase.physical c q 0 (.old .left 0))⟩,
     ⟨.fresh s.level (.neg (exBody s φ)) n,some 0⟩,⟨.notF j,some 0⟩,⟨.andT g b,some 0⟩]
    ([pos g,pos b,pos j,neg (.neg j),neg U] ++ C)

theorem exWalk (k : Nat) (ν : Names) (c : Ctx) (a : Fm) (side : Seq) (s : SortTy) :
    ExWalk k ν c a side s := by
  unfold ExWalk
  dsimp only
  refine .step ?_ rfl (.step ?_ ?_ (.step ?_ rfl (.step ?_ rfl .done)))
  · exact oldLeft0 ν c (.ex s a) side.ant side.suc
  · rfl
  · exact decide_eq_true (Nat.le_refl _)
  all_goals rfl

theorem finishGeometry {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (W : Wanted)
    (walk : WalkOK k (bracket F) W.reads (W.arc.formArc.added ++ bracket F))
    (d : Cursor)
    (move : moveWith (fun _ => some u.source.header) u.source.cursor W.arc.formArc.arm = some d)
    (target : d.targetPath = u.source.cursor.targetPath ++ W.arc.formArc.thinPath ++ [0])
    (source : d.proof = W.authoredChild)
    (scope : (StockLazyLogicalPlan.scopeFrame d).scope = W.inner.scope)
    (check : infer d.ctx d.proof = some W.innerQ) (size : d.ctx.length = k)
    (roof : roofOf (nominal d.binders) d.ctx W.innerQ = roofOf W.inner.names W.innerCtx W.innerQ)
    (inc : ∃ is, incidence u.source.cursor.ctx u.source.header W.arc = some is ∧
      RowsAt (W.arc.formArc.added ++ bracket F) is (roofOf W.inner.names W.innerCtx W.innerQ)) :
    Nonempty (Geometry u W) := by
  obtain ⟨is,found,shape⟩ := inc
  have actualRows : RowsAt (W.arc.formArc.added ++ bracket F) is (roofOf (nominal d.binders) d.ctx W.innerQ) :=
    roof.symm ▸ shape
  obtain ⟨⟨D,tr⟩,_,eq⟩ := totalWalk (site:=u.source.path) (tag:=0) walk
  have realRows := eq.symm ▸ actualRows
  obtain ⟨⟨E,mp⟩,_,final⟩ := totalPull realRows
  have wellD := walkWell walk u.sorted
  have wellE := StockLazyShellLocal.wellPull mp (eq.symm ▸ wellD)
  have safe : well k (roofOf (nominal d.binders) d.ctx W.innerQ) = true := by
    change bracket E = _ at final
    simpa only [final] using wellE
  exact ⟨⟨walk,d,move,target,source,scope,check,size,is,found,actualRows,safe⟩⟩

theorem allGeometry {R : Root} {k : Nat} {Fs : Frame} (u : Handle R k Fs)
    {s : SortTy} {a : Fm} {side : Seq} {p : Pf} (head : u.source.cursor.proof = .allR s a side p)
    (W : Wanted)
    (authored : eigenRecipe (StockLazyLogicalPlan.scopeFrame u.source.cursor) u.source.cursor.ctx
     u.source.path u.source.cursor.targetPath u.source.cursor.proof = some W) :
    Nonempty (Geometry u W) := by
  have inc := StockIndexedAuthoredEigen.scopedAllHandle u head W authored
  have check := u.source.checked
  rw [head] at check authored
  obtain ⟨_,parent,child⟩ := StockIndexedAuthoredEigen.allInput check
  rw [parent] at check
  unfold eigenRecipe at authored
  rw [check] at authored
  dsimp [Bind.bind,Option.bind] at authored
  rw [child] at authored
  dsimp [Bind.bind,Option.bind,Pure.pure] at authored
  cases Option.some.inj authored
  let c := u.source.cursor
  let n := bound (roofOf (nominal c.binders) c.ctx ⟨side.ant,.all s a::side.suc⟩)
  let d : Cursor :=
    ⟨c.ctx.push s,c.sourcePath++[0],c.targetPath++[0,0,0,0,0],p,c.binders++[⟨c.sourcePath,s,n⟩]⟩
  have actual : moveWith (fun _ => some u.source.header) c 0 = some d := by
    simp [moveWith,c,head,parent,d,n,roofOf]
  have path := StockIndexedAuthoredEigen.seekSourcePath R u.source.path c u.source.original
  have scope : (StockLazyLogicalPlan.scopeFrame d).scope =
      ((StockLazyLogicalPlan.scopeFrame c).enter ⟨u.source.path,s,n⟩).scope := by
    simp [d,StockLazyLogicalPlan.scopeFrame,StockLogicalInput23.Frame.enter,path]
  have layout : roofOf (nominal d.binders) d.ctx ⟨(side.lift s 0).ant,a::(side.lift s 0).suc⟩ =
      roofOf ((StockLazyLogicalPlan.scopeFrame c).enter ⟨u.source.path,s,n⟩).names (c.ctx.push s)
        ⟨(side.lift s 0).ant,a::(side.lift s 0).suc⟩ := by
    simp [d,StockIndexedEigenRows.nominalSnoc,StockLazyLogicalPlan.scopeFrame,StockLogicalInput23.Frame.enter]
  apply finishGeometry u _ _ d actual (by simp [d,c]) rfl scope child _ layout inc
  · have shape : bracket Fs = roofOf (nominal c.binders) c.ctx ⟨side.ant,.all s a::side.suc⟩ := by
      exact u.frame.trans (congrArg (roofOf (nominal c.binders) c.ctx) parent)
    rw [shape]
    exact allWalk k (nominal c.binders) c.ctx a side s
  · exact (Ctx.push_length c.ctx s).trans u.height

theorem exGeometry {R : Root} {k : Nat} {Fs : Frame} (u : Handle R k Fs)
    {s : SortTy} {a : Fm} {side : Seq} {p : Pf} (head : u.source.cursor.proof = .exL s a side p)
    (W : Wanted)
    (authored : eigenRecipe (StockLazyLogicalPlan.scopeFrame u.source.cursor) u.source.cursor.ctx
     u.source.path u.source.cursor.targetPath u.source.cursor.proof = some W) :
    Nonempty (Geometry u W) := by
  have inc := StockIndexedAuthoredEigen.scopedExHandle u head W authored
  have check := u.source.checked
  rw [head] at check authored
  obtain ⟨_,parent,child⟩ := StockIndexedAuthoredEigen.exInput check
  rw [parent] at check
  unfold eigenRecipe at authored
  rw [check] at authored
  dsimp [Bind.bind,Option.bind] at authored
  rw [child] at authored
  dsimp [Bind.bind,Option.bind,Pure.pure] at authored
  cases Option.some.inj authored
  let c := u.source.cursor
  let U := E.all s.level (.neg (exBody s (form (enter (nominal c.binders) s) a)))
  let n := bound (neg U :: roofOf (nominal c.binders) c.ctx ⟨.ex s a::side.ant,side.suc⟩)
  let d : Cursor :=
    ⟨c.ctx.push s,c.sourcePath++[0],c.targetPath++[0,0,0,0,0],p,c.binders++[⟨c.sourcePath,s,n⟩]⟩
  have actual : moveWith (fun _ => some u.source.header) c 0 = some d := by
    simp [moveWith,c,head,parent,d,n,U,roofOf]
  have path := StockIndexedAuthoredEigen.seekSourcePath R u.source.path c u.source.original
  have scope : (StockLazyLogicalPlan.scopeFrame d).scope =
      ((StockLazyLogicalPlan.scopeFrame c).enter ⟨u.source.path,s,n⟩).scope := by
    simp [d,StockLazyLogicalPlan.scopeFrame,StockLogicalInput23.Frame.enter,path]
  have layout : roofOf (nominal d.binders) d.ctx ⟨a::(side.lift s 0).ant,(side.lift s 0).suc⟩ =
      roofOf ((StockLazyLogicalPlan.scopeFrame c).enter ⟨u.source.path,s,n⟩).names (c.ctx.push s)
        ⟨a::(side.lift s 0).ant,(side.lift s 0).suc⟩ := by
    simp [d,StockIndexedEigenRows.nominalSnoc,StockLazyLogicalPlan.scopeFrame,StockLogicalInput23.Frame.enter]
  apply finishGeometry u _ _ d actual (by simp [d,c]) rfl scope child _ layout inc
  · have shape : bracket Fs = roofOf (nominal c.binders) c.ctx ⟨.ex s a::side.ant,side.suc⟩ := by
      exact u.frame.trans (congrArg (roofOf (nominal c.binders) c.ctx) parent)
    rw [shape]
    exact exWalk k (nominal c.binders) c.ctx a side s
  · exact (Ctx.push_length c.ctx s).trans u.height

#print axioms allWalk
#print axioms exWalk
#print axioms finishGeometry
#print axioms allGeometry
#print axioms exGeometry
end StockIndexedEigenGeometry
