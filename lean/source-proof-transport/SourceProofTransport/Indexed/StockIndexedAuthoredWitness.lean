import SourceProofTransport.Indexed.StockIndexedAuthoredEigen
import SourceProofTransport.Source.StockCanonicalArcAll

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedAuthoredWitness
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockCanonicalArc (RowsAt incidence)
open StockCanonicalArcAll (WitnessWanted specializes)
open StockNominalShells (bracket G B exBody guardsAt)
open StockLogicalInput23 (Frame oldGuards)
open StockIndexedFormulaIncidence (AtFormula Match oldLeft oldRight introduced combine)

theorem allInput {c : Ctx} {s : SortTy} {a : Fm} {w : Tm} {p : Pf} {q : Seq}
    (h : infer c (.allL s a w p) = some q) :
    w.ty = s ∧ ∃ L D, q = ⟨.all s a::L,D⟩ ∧ infer c p = some ⟨a.subst s 0 w::L,D⟩ := by
  simp only [infer] at h
  split at h
  · rename_i session
    have wType : w.ty = s := of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp session).2).2
    cases child : infer c p with
    | none => simp [child] at h
    | some r =>
      rcases r with ⟨L,D⟩
      cases L with
      | nil => simp [child] at h
      | cons f L =>
        simp only [child] at h
        split at h
        · rename_i equal
          exact ⟨wType,L,D,(Option.some.inj h).symm,by rw [equal]⟩
        · contradiction
  · contradiction

theorem exInput {c : Ctx} {s : SortTy} {a : Fm} {w : Tm} {p : Pf} {q : Seq}
    (h : infer c (.exR s a w p) = some q) :
    w.ty = s ∧ ∃ L D, q = ⟨L,.ex s a::D⟩ ∧ infer c p = some ⟨L,a.subst s 0 w::D⟩ := by
  simp only [infer] at h
  split at h
  · rename_i session
    have wType : w.ty = s := of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp session).2).2
    cases child : infer c p with
    | none => simp [child] at h
    | some r =>
      rcases r with ⟨L,D⟩
      cases D with
      | nil => simp [child] at h
      | cons f D =>
        simp only [child] at h
        split at h
        · rename_i equal
          exact ⟨wType,L,D,(Option.some.inj h).symm,by rw [equal]⟩
        · contradiction
  · contradiction

theorem allWitnessRows {F : Frame} (closed : ∀ t j, StockGroundTarget.ClosedAt 0 (F.names t j))
    {c : Ctx} {s : SortTy} {a : Fm} {w : Tm} {p : Pf} {q : Seq} {src dst : Site}
    (accept : infer c (.allL s a w p) = some q) (W : WitnessWanted)
    (authored : specializes F c src dst (.allL s a w p) = some W) :
    ∃ is, incidence c q W.body.arc = some is ∧
      RowsAt (W.body.arc.formArc.added ++ bracket F.names c q)
        is (bracket W.body.inner.names W.body.innerCtx W.body.innerQ) := by
  obtain ⟨wt,L,D,parent,child⟩ := allInput accept
  subst q
  unfold specializes at authored
  rw [accept] at authored
  dsimp [Bind.bind,Option.bind] at authored
  rw [child] at authored
  dsimp [Bind.bind,Option.bind,Pure.pure] at authored
  cases Option.some.inj authored
  let q : Seq := ⟨.all s a :: L,D⟩
  let t := obj F.names w
  let b := B (form (enter F.names s) a) t
  let g := G s t
  let j := E.conj g (.neg b)
  let added : Br := [pos b,neg (.neg b),neg j,pos (.neg j)]
  have value : b = form F.names (a.subst s 0 w) := StockGroundSource.formInstantiate F.names closed w wt a
  apply combine (C:=bracket F.names c q) rfl
  · have proof := StockIndexedEigenRows.plainGuards (ν:=F.names) c added
      (q.ant.map (fun a => pos (form F.names a)) ++ q.suc.map (fun a => neg (form F.names a)))
    change ∃ gs, (oldGuards c).mapM (fun x => StockCanonicalArc.guardIndex c added.length x.origin) = some gs ∧
      RowsAt (added ++ bracket F.names c q) gs (guardsAt F.names c)
    simpa only [bracket,List.append_assoc] using proof
  · change Match (AtFormula c q added.length (added ++ bracket F.names c q))
      (.introduced 0 :: StockLogicalBase.older .left 1 L.length)
      (pos (form F.names (a.subst s 0 w)) :: L.map (fun a => pos (form F.names a)))
    refine Match.cons (introduced c q added ?_) ?_
    · change some (pos b) = _
      rw [value]
    · apply oldLeft
      intro i v h
      exact ⟨v,by simpa [q,Nat.add_comm] using h,rfl⟩
  · change Match (AtFormula c q added.length (added ++ bracket F.names c q))
      (StockLogicalBase.older .right 0 D.length) (D.map (fun a => neg (form F.names a)))
    apply oldRight
    intro i v h
    exact ⟨v,by simpa [q] using h,rfl⟩

theorem exWitnessRows {F : Frame} (closed : ∀ t j, StockGroundTarget.ClosedAt 0 (F.names t j))
    {c : Ctx} {s : SortTy} {a : Fm} {w : Tm} {p : Pf} {q : Seq} {src dst : Site}
    (accept : infer c (.exR s a w p) = some q) (W : WitnessWanted)
    (authored : specializes F c src dst (.exR s a w p) = some W) :
    ∃ is, incidence c q W.body.arc = some is ∧
      RowsAt (W.body.arc.formArc.added ++ bracket F.names c q)
        is (bracket W.body.inner.names W.body.innerCtx W.body.innerQ) := by
  obtain ⟨wt,L,D,parent,child⟩ := exInput accept
  subst q
  unfold specializes at authored
  rw [accept] at authored
  dsimp [Bind.bind,Option.bind] at authored
  rw [child] at authored
  dsimp [Bind.bind,Option.bind,Pure.pure] at authored
  cases Option.some.inj authored
  let q : Seq := ⟨L,.ex s a :: D⟩
  let t := obj F.names w
  let b := B (form (enter F.names s) a) t
  let g := G s t
  let j := E.conj g b
  let U := E.all s.level (.neg (exBody s (form (enter F.names s) a)))
  let added : Br := [neg b,neg j,pos (.neg j),pos U]
  have value : b = form F.names (a.subst s 0 w) := StockGroundSource.formInstantiate F.names closed w wt a
  apply combine (C:=bracket F.names c q) rfl
  · have proof := StockIndexedEigenRows.plainGuards (ν:=F.names) c added
      (q.ant.map (fun a => pos (form F.names a)) ++ q.suc.map (fun a => neg (form F.names a)))
    change ∃ gs, (oldGuards c).mapM (fun x => StockCanonicalArc.guardIndex c added.length x.origin) = some gs ∧
      RowsAt (added ++ bracket F.names c q) gs (guardsAt F.names c)
    simpa only [bracket,List.append_assoc] using proof
  · change Match (AtFormula c q added.length (added ++ bracket F.names c q))
      (StockLogicalBase.older .left 0 L.length) (L.map (fun a => pos (form F.names a)))
    apply oldLeft
    intro i v h
    exact ⟨v,by simpa [q] using h,rfl⟩
  · change Match (AtFormula c q added.length (added ++ bracket F.names c q))
      (.introduced 0 :: StockLogicalBase.older .right 1 D.length)
      (neg (form F.names (a.subst s 0 w)) :: D.map (fun a => neg (form F.names a)))
    refine Match.cons (introduced c q added ?_) ?_
    · change some (neg b) = _
      rw [value]
    · apply oldRight
      intro i v h
      exact ⟨v,by simpa [q,Nat.add_comm] using h,rfl⟩

theorem witnessAllHandle {R : StockTheoryLeafEnvelope.Root} {k : Nat} {Fs : StockIndexedCutTree.Frame}
    (u : StockLazyShellLocal.Handle R k Fs) {s : SortTy} {a : Fm} {w : Tm} {p : Pf}
    (head : u.source.cursor.proof = .allL s a w p) (W : WitnessWanted)
    (authored : specializes (StockLazyLogicalPlan.scopeFrame u.source.cursor) u.source.cursor.ctx
       u.source.path u.source.cursor.targetPath u.source.cursor.proof = some W) :
    ∃ is, incidence u.source.cursor.ctx u.source.header W.body.arc = some is ∧
      RowsAt (W.body.arc.formArc.added ++ StockIndexedCutTree.bracket Fs) is
        (bracket W.body.inner.names W.body.innerCtx W.body.innerQ) := by
  have check := u.source.checked
  rw [head] at check authored
  rw [u.frame]
  exact allWitnessRows (StockIndexedEigenRows.nominalClosed u.source.cursor.binders) check W authored

theorem witnessExHandle {R : StockTheoryLeafEnvelope.Root} {k : Nat} {Fs : StockIndexedCutTree.Frame}
    (u : StockLazyShellLocal.Handle R k Fs) {s : SortTy} {a : Fm} {w : Tm} {p : Pf}
    (head : u.source.cursor.proof = .exR s a w p) (W : WitnessWanted)
    (authored : specializes (StockLazyLogicalPlan.scopeFrame u.source.cursor) u.source.cursor.ctx
       u.source.path u.source.cursor.targetPath u.source.cursor.proof = some W) :
    ∃ is, incidence u.source.cursor.ctx u.source.header W.body.arc = some is ∧
      RowsAt (W.body.arc.formArc.added ++ StockIndexedCutTree.bracket Fs) is
        (bracket W.body.inner.names W.body.innerCtx W.body.innerQ) := by
  have check := u.source.checked
  rw [head] at check authored
  rw [u.frame]
  exact exWitnessRows (StockIndexedEigenRows.nominalClosed u.source.cursor.binders) check W authored

#print axioms allWitnessRows
#print axioms exWitnessRows
#print axioms witnessAllHandle
#print axioms witnessExHandle
end StockIndexedAuthoredWitness
