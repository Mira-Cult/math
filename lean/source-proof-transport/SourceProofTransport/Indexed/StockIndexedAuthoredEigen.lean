import SourceProofTransport.Indexed.StockIndexedFormulaIncidence
import SourceProofTransport.Lazy.StockLazyLogicalPlan

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedAuthoredEigen
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockCanonicalArc (Wanted RowsAt eigenRecipe incidence)
open StockNominalShells (bracket push guardsAt G B allBody exBody)
open StockIndexedEigenRows (olderFormula bodyFormula nominalClosed nominalSnoc)
open StockIndexedFormulaIncidence (AtFormula Match oldLeft oldRight introduced combine)
open StockLogicalInput23 (Frame)
open StockTheoryLeafEnvelope (Cursor nominal moveWith)

theorem allInput {c : Ctx} {s : SortTy} {a : Fm} {side : Seq} {p : Pf} {q : Seq}
    (h : infer c (.allR s a side p) = some q) :
    c.allows s = true ∧ q = ⟨side.ant,.all s a::side.suc⟩ ∧
      infer (c.push s) p = some ⟨(side.lift s 0).ant,a::(side.lift s 0).suc⟩ := by
  simp only [infer] at h
  split at h
  · rename_i wf
    split at h
    · rename_i r child
      split at h
      · rename_i shape
        exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wf).1).1,
          (Option.some.inj h).symm,child.trans (congrArg some shape)⟩
      · contradiction
    · contradiction
  · contradiction

theorem exInput {c : Ctx} {s : SortTy} {a : Fm} {side : Seq} {p : Pf} {q : Seq}
    (h : infer c (.exL s a side p) = some q) :
    c.allows s = true ∧ q = ⟨.ex s a::side.ant,side.suc⟩ ∧
      infer (c.push s) p = some ⟨a::(side.lift s 0).ant,(side.lift s 0).suc⟩ := by
  simp only [infer] at h
  split at h
  · rename_i wf
    split at h
    · rename_i r child
      split at h
      · rename_i shape
        exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wf).1).1,
          (Option.some.inj h).symm,child.trans (congrArg some shape)⟩
      · contradiction
    · contradiction
  · contradiction

private theorem oldAcross (ν : Names) (s : SortTy) (w : E) (xs : List Fm)
    (j : Nat) (v : Fm) (h : (xs.map (Fm.lift s 0))[j]? = some v) :
    ∃ a, xs[j]? = some a ∧ form (push ν s w) v = form ν a := by
  simp only [List.getElem?_map] at h
  cases e : xs[j]? with
  | none => simp [e] at h
  | some a =>
    have same : a.lift s 0 = v := by simpa [e] using h
    exact ⟨a,rfl,same ▸ olderFormula ν s w a⟩

theorem guardAtNominal (s : SortTy) (n : Nat) : G s (.p s.level n) = E.guard s (.p s.level n) := by
  exact StockGroundTarget.mapGuard
    (StockGroundTarget.plugAction (.p s.level n) (True.intro : StockGroundTarget.ClosedAt 0 (.p s.level n)))
    s 0 (.slot 0)

theorem allRecipeRows {F : Frame} (closed : ∀ t j, StockGroundTarget.ClosedAt 0 (F.names t j))
    {c : Ctx} {s : SortTy} {a : Fm} {side : Seq} {p : Pf} {q : Seq} {src dst : Site}
    (accept : infer c (.allR s a side p) = some q) (W : Wanted)
    (authored : eigenRecipe F c src dst (.allR s a side p) = some W) :
    ∃ is, incidence c q W.arc = some is ∧
      RowsAt (W.arc.formArc.added ++ bracket F.names c q) is (bracket W.inner.names W.innerCtx W.innerQ) := by
  obtain ⟨_,parent,child⟩ := allInput accept
  subst q
  unfold eigenRecipe at authored
  rw [accept] at authored
  dsimp [Bind.bind,Option.bind] at authored
  rw [child] at authored
  dsimp [Bind.bind,Option.bind,Pure.pure] at authored
  cases Option.some.inj authored
  let q : Seq := ⟨side.ant,.all s a::side.suc⟩
  let n := bound (bracket F.names c q)
  let w := E.p s.level n
  let b := B (form (enter F.names s) a) w
  let g := G s w
  let j := E.conj g (.neg b)
  let added : Br := [neg b,pos g,pos (.neg b),pos j,neg (.neg j)]
  have matrix : b = form (push F.names s w) a :=
    bodyFormula F.names closed s w (True.intro : StockGroundTarget.ClosedAt 0 w) a
  apply combine (C:=bracket F.names c q) rfl
  · have loc : added[1]? = some (pos (.guard s w)) := by
      change some (pos (G s (.p s.level n))) = _
      rw [guardAtNominal]
    have proof := StockIndexedEigenRows.eigenGuards (ν:=F.names) c s w added
      (q.ant.map (fun t => pos (form F.names t)) ++ q.suc.map (fun t => neg (form F.names t))) 1 loc
    change ∃ gs, (StockLogicalInput23.openedGuards c s 1).mapM
      (fun x => StockCanonicalArc.guardIndex c added.length x.origin) = some gs ∧
        RowsAt (added ++ bracket F.names c q) gs (guardsAt (push F.names s w) (c.push s))
    simpa only [bracket,List.append_assoc] using proof
  · change Match (AtFormula c q added.length (added ++ bracket F.names c q))
      (StockLogicalBase.older .left 0 (side.ant.map (Fm.lift s 0)).length)
      ((side.ant.map (Fm.lift s 0)).map (fun t => pos (form (push F.names s w) t)))
    apply oldLeft
    intro i v h
    simpa only [q,Nat.zero_add] using oldAcross F.names s w side.ant i v h
  · change Match (AtFormula c q added.length (added ++ bracket F.names c q))
      (.introduced 0 :: StockLogicalBase.older .right 1 (side.suc.map (Fm.lift s 0)).length)
      (neg (form (push F.names s w) a) :: (side.suc.map (Fm.lift s 0)).map (fun t => neg (form (push F.names s w) t)))
    refine Match.cons (introduced c q added ?_) ?_
    · change some (neg b) = _
      rw [matrix]
    · apply oldRight
      intro i v h
      obtain ⟨b0,hit,same⟩ := oldAcross F.names s w side.suc i v h
      exact ⟨b0,by simpa [q,Nat.add_comm] using hit,same⟩

theorem exRecipeRows {F : Frame} (closed : ∀ t j, StockGroundTarget.ClosedAt 0 (F.names t j))
    {c : Ctx} {s : SortTy} {a : Fm} {side : Seq} {p : Pf} {q : Seq} {src dst : Site}
    (accept : infer c (.exL s a side p) = some q) (W : Wanted)
    (authored : eigenRecipe F c src dst (.exL s a side p) = some W) :
    ∃ is, incidence c q W.arc = some is ∧
      RowsAt (W.arc.formArc.added ++ bracket F.names c q) is (bracket W.inner.names W.innerCtx W.innerQ) := by
  obtain ⟨_,parent,child⟩ := exInput accept
  subst q
  unfold eigenRecipe at authored
  rw [accept] at authored
  dsimp [Bind.bind,Option.bind] at authored
  rw [child] at authored
  dsimp [Bind.bind,Option.bind,Pure.pure] at authored
  cases Option.some.inj authored
  let q : Seq := ⟨.ex s a::side.ant,side.suc⟩
  let U := E.all s.level (.neg (exBody s (form (enter F.names s) a)))
  let n := bound (neg U :: bracket F.names c q)
  let w := E.p s.level n
  let b := B (form (enter F.names s) a) w
  let g := G s w
  let j := E.conj g b
  let added : Br := [pos g,pos b,pos j,neg (.neg j),neg U]
  have matrix : b = form (push F.names s w) a :=
    bodyFormula F.names closed s w (True.intro : StockGroundTarget.ClosedAt 0 w) a
  apply combine (C:=bracket F.names c q) rfl
  · have loc : added[0]? = some (pos (.guard s w)) := by
      change some (pos (G s (.p s.level n))) = _
      rw [guardAtNominal]
    have proof := StockIndexedEigenRows.eigenGuards (ν:=F.names) c s w added
      (q.ant.map (fun t => pos (form F.names t)) ++ q.suc.map (fun t => neg (form F.names t))) 0 loc
    change ∃ gs, (StockLogicalInput23.openedGuards c s 0).mapM
      (fun x => StockCanonicalArc.guardIndex c added.length x.origin) = some gs ∧
        RowsAt (added ++ bracket F.names c q) gs (guardsAt (push F.names s w) (c.push s))
    simpa only [bracket,List.append_assoc] using proof
  · change Match (AtFormula c q added.length (added ++ bracket F.names c q))
      (.introduced 1 :: StockLogicalBase.older .left 1 (side.ant.map (Fm.lift s 0)).length)
      (pos (form (push F.names s w) a) :: (side.ant.map (Fm.lift s 0)).map (fun t => pos (form (push F.names s w) t)))
    refine Match.cons (introduced c q added ?_) ?_
    · change some (pos b) = _
      rw [matrix]
    · apply oldLeft
      intro i v h
      obtain ⟨b0,hit,same⟩ := oldAcross F.names s w side.ant i v h
      exact ⟨b0,by simpa [q,Nat.add_comm] using hit,same⟩
  · change Match (AtFormula c q added.length (added ++ bracket F.names c q))
      (StockLogicalBase.older .right 0 (side.suc.map (Fm.lift s 0)).length)
      ((side.suc.map (Fm.lift s 0)).map (fun t => neg (form (push F.names s w) t)))
    apply oldRight
    intro i v h
    simpa only [q,Nat.zero_add] using oldAcross F.names s w side.suc i v h

theorem stepSourcePath (f : Unit → Option Seq) (a b : Cursor) (i : Nat)
    (taken : moveWith f a i = some b) : b.sourcePath = a.sourcePath ++ [i] := by
  unfold moveWith at taken
  split at taken <;> try contradiction
  all_goals try { cases Option.some.inj taken; rfl }
  all_goals
    cases e : f () with
    | none => simp [e] at taken
    | some q =>
      simp [e] at taken
      cases taken
      rfl

theorem foldSourcePath (is : Site) (a b : Cursor)
    (taken : is.foldlM StockTheoryLeafEnvelope.move a = some b) :
    b.sourcePath = a.sourcePath ++ is := by
  induction is generalizing a with
  | nil =>
    change some a = some b at taken
    cases Option.some.inj taken
    simp
  | cons i is ih =>
    rw [List.foldlM_cons] at taken
    cases st : StockTheoryLeafEnvelope.move a i with
    | none => simp [st] at taken
    | some c =>
      simp [st] at taken
      rw [ih c taken,stepSourcePath _ a c i st,List.append_assoc]
      rfl

theorem seekSourcePath (R : StockTheoryLeafEnvelope.Root) (is : Site) (b : Cursor)
    (taken : StockTheoryLeafEnvelope.seek R is = some b) : b.sourcePath = is := by
  unfold StockTheoryLeafEnvelope.seek at taken
  cases h : infer R.context R.original with
  | none => simp [h] at taken
  | some q =>
    simp [h] at taken
    exact foldSourcePath is ⟨R.context,[],[],R.original,[]⟩ b taken

theorem scopedAllHandle {R : StockTheoryLeafEnvelope.Root} {k : Nat} {Fs : StockIndexedCutTree.Frame}
    (u : StockLazyShellLocal.Handle R k Fs) {s : SortTy} {a : Fm} {side : Seq} {p : Pf}
    (head : u.source.cursor.proof = .allR s a side p) (W : Wanted)
    (authored : eigenRecipe (StockLazyLogicalPlan.scopeFrame u.source.cursor) u.source.cursor.ctx
       u.source.path u.source.cursor.targetPath u.source.cursor.proof = some W) :
    ∃ is, incidence u.source.cursor.ctx u.source.header W.arc = some is ∧
      RowsAt (W.arc.formArc.added ++ StockIndexedCutTree.bracket Fs) is
        (bracket W.inner.names W.innerCtx W.innerQ) := by
  have check := u.source.checked
  rw [head] at check authored
  rw [u.frame]
  exact allRecipeRows (nominalClosed u.source.cursor.binders) check W authored

theorem scopedExHandle {R : StockTheoryLeafEnvelope.Root} {k : Nat} {Fs : StockIndexedCutTree.Frame}
    (u : StockLazyShellLocal.Handle R k Fs) {s : SortTy} {a : Fm} {side : Seq} {p : Pf}
    (head : u.source.cursor.proof = .exL s a side p) (W : Wanted)
    (authored : eigenRecipe (StockLazyLogicalPlan.scopeFrame u.source.cursor) u.source.cursor.ctx
       u.source.path u.source.cursor.targetPath u.source.cursor.proof = some W) :
    ∃ is, incidence u.source.cursor.ctx u.source.header W.arc = some is ∧
      RowsAt (W.arc.formArc.added ++ StockIndexedCutTree.bracket Fs) is
        (bracket W.inner.names W.innerCtx W.innerQ) := by
  have check := u.source.checked
  rw [head] at check authored
  rw [u.frame]
  exact exRecipeRows (nominalClosed u.source.cursor.binders) check W authored

#print axioms allInput
#print axioms exInput
#print axioms allRecipeRows
#print axioms exRecipeRows
#print axioms seekSourcePath
#print axioms scopedAllHandle
#print axioms scopedExHandle
end StockIndexedAuthoredEigen
