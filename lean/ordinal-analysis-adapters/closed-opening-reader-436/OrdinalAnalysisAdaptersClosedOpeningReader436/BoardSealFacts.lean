import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardDefaultEvaluation
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem sealStencilExact {q : Plan} {m d a : Nat} {r : Plan} {w : Raw.Stencil 0}
    (h : q.build m d q.pool.length a=some (.seal r w)) {b : Form}
    (hb : r.goal.body=some b) : w.u=b.wire := by
  unfold Plan.build at h
  dsimp only at h
  split at h
  · generalize hr : (clock 0 d).select q.fuel q.pool.length a=raw at h
    cases raw with
    | pick i => simp [Plan.choice] at h
    | bind p =>
      simp only [Plan.choice] at h
      cases hq : q.childBind with
      | none => simp [hq] at h
      | some r =>
        rw [hq] at h
        change (if r.valid m d then some (Action.bind (W:=Raw.Stencil 0) r) else none)=some (Action.seal _ _) at h
        split at h <;> cases h
    | feed p t => simp [Plan.choice] at h
    | replay p =>
      simp only [Plan.choice] at h
      cases hq : (Form.get d (d+1) (a/5)).1.body with
      | none => simp [hq] at h
      | some b =>
        rw [hq] at h
        change (if (q.child (Form.get d (d+1) (a/5)).1).valid m d && q.canReplay (Form.get d (d+1) (a/5)).1 b then some (Action.replay (W:=Raw.Stencil 0) (q.child (Form.get d (d+1) (a/5)).1)) else none)=some (Action.seal _ _) at h
        split at h <;> cases h
    | «seal» p w' =>
      simp only [Plan.choice] at h
      generalize hf : Form.get d (d+1) (a/5)=fy at h
      obtain ⟨f,y⟩:=fy
      cases he : f.body with
      | none => simp [he] at h
      | some b' =>
        rw [he] at h
        change (if (q.child f).valid m d && q.canSeal m d f (Form.get d (d+1) y).1 b' then if ht : b'.wire.height≤d then some (Action.seal (q.child f) (⟨d,b'.wire,ht⟩ : Raw.Stencil 0)) else none else none)=some (Action.seal _ _) at h
        split at h
        · split at h
          · cases h
            change f.body=some b at hb
            rw [he] at hb
            cases hb
            rfl
          · contradiction
        · contradiction
  · contradiction

theorem openingTermRaw {Γ : List Ty} (b D : Form) (z : Nat) (hb : b.fits 1) (hd : D.fits z)
    (hp : (Form.plug D b).fits z)
    (f : Checked Γ (.all (.arr (.var 0) (valueType b)))) (dd : Checked Γ (valueType D)) :
    (openingTerm b D z hb hd hp f dd).term=.app (.spec f.term) dd.term := by
  unfold openingTerm
  simp only [Checked.app]
  erw [castTypeTerm]
  rfl

def sealRaw (F b D : Form) (f dd : Term) : Term :=
  rawLet f (rawTick (.app (wireRawDir (markedShape D b) false)
    (.app (.spec (.app (padRaw F) (.var 0))) dd.weaken)))

theorem sealClosedRaw {Γ : List Ty} (b D : Form) (z : Nat) (hb : b.fits 1) (hd : D.fits z)
    (hp : (Form.plug D b).fits z)
    (f : Checked Γ (valueType (.closed b))) (dd : Checked Γ (valueType D)) :
    (sealClosedDir b D z hb hd hp f dd).term=sealRaw (.closed b) b D f.term dd.term := by
  unfold sealClosedDir sealRaw
  simp only [Checked.letIn,Checked.app,Checked.lam,Checked.tick,Checked.weaken,Checked.draw,
    Checked.appendEnv,Checked.top,Checked.var,rawLet,rawTick]
  erw [wireRawDirExact,openingTermRaw]
  change rawLet f.term (rawTick (.app (wireRawDir (markedShape D b) false)
    (.app (.spec (.app (pad (.closed b) z hb).term (.var 0))) dd.term.weaken)))=_
  erw [padRawExact]
  rfl

theorem sealFoldRaw {Γ : List Ty} (b D : Form) (z : Nat) (hb : b.fits 1) (hplain : b.plain) (hd : D.fits z)
    (hp : (Form.plug D b).fits z)
    (f : Checked Γ (valueType (.fold b))) (dd : Checked Γ (valueType D)) :
    (sealFoldDir b D z hb hplain hd hp f dd).term=sealRaw (.fold b) b D f.term dd.term := by
  unfold sealFoldDir sealRaw
  simp only [Checked.letIn,Checked.app,Checked.lam,Checked.tick,Checked.weaken,Checked.draw,
    Checked.appendEnv,Checked.top,Checked.var,rawLet,rawTick]
  erw [wireRawDirExact,openingTermRaw]
  have hf : (Form.fold b).fits z := by simp [Form.fits,hb,hplain]
  change rawLet f.term (rawTick (.app (wireRawDir (markedShape D b) false)
    (.app (.spec (.app (pad (.fold b) z hf).term (.var 0))) dd.term.weaken)))=_
  erw [padRawExact]
  rfl

#print axioms sealStencilExact
#print axioms sealClosedRaw
end Aperture.Graded.Port.DirectReader
