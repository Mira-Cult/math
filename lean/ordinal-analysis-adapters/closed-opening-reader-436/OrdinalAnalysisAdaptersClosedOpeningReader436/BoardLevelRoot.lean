import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLevelCompile
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked Aperture.Graded

theorem buildSealOperandCheck {q : Plan} {m d a : Nat} {r : Plan} {w : Raw.Stencil 0}
    (h : q.build m d q.pool.length a=some (.seal r w)) :
    let D := (Form.get d (d+1) (Form.get d (d+1) (a/5)).2).1
    D.check m d q.depth := by
  unfold Plan.build at h
  dsimp only at h
  split at h
  · generalize hr : (clock 0 d).select q.fuel q.pool.length a=raw at h
    cases raw with
    | pick i => simp only [Plan.choice] at h; split at h <;> simp at h
    | bind p =>
      simp only [Plan.choice] at h
      cases hb : q.childBind with
      | none => simp [hb] at h
      | some t =>
        rw [hb] at h
        change (if t.valid m d then (some (.bind t) : Option Move) else none)=some (.seal r w) at h
        split at h <;> simp at h
    | feed p t => simp only [Plan.choice] at h; split at h <;> simp at h
    | replay p =>
      simp only [Plan.choice] at h
      cases hb : (Form.get d (d+1) (a/5)).1.body with
      | none => simp [hb] at h
      | some b =>
        rw [hb] at h
        change (if (q.child (Form.get d (d+1) (a/5)).1).valid m d && q.canReplay (Form.get d (d+1) (a/5)).1 b then (some (.replay (q.child (Form.get d (d+1) (a/5)).1)) : Option Move) else none)=some (.seal r w) at h
        split at h <;> simp at h
    | «seal» p wire =>
      simp only [Plan.choice] at h
      generalize hf : Form.get d (d+1) (a/5)=fy at h
      obtain ⟨f,y⟩:=fy
      cases hb : f.body with
      | none => simp [hb] at h
      | some b =>
        rw [hb] at h
        change (if (q.child f).valid m d && q.canSeal m d f (Form.get d (d+1) y).1 b then if ht : b.wire.height≤d then (some (.seal (q.child f) ⟨d,b.wire,ht⟩) : Option Move) else none else none)=some (.seal r w) at h
        split at h
        · rename_i hv
          split at h
          · obtain ⟨_,hs⟩:=(Bool.and_eq_true _ _).mp hv
            simp only [Plan.canSeal,Bool.and_eq_true,decide_eq_true_eq] at hs
            dsimp only
            exact hs.1.1
          · contradiction
        · contradiction
  · contradiction

theorem compileDigitDirLevel {q : Plan} {m d : Nat} (h : q.valid m d) (rec : Builder m d) (hr : BuilderWithin m d rec) (a : Nat) :
    Within (m+1) (compileDigitDir h rec a) := by
  unfold compileDigitDir
  split
  · exact fallbackLevel h
  · rename_i i he
    exact pickLevel _ (canonicalPoolLevel h) i _ _ (fallbackLevel h)
  · exact bindBranchLevel h rec hr
  · exact feedBranchLevel h rec hr _
  · rename_i r w he
    exact sealBranchDirLevel h rec hr _ _ (formAtLevel (buildSealOperandCheck he)).2
  · exact replayBranchLevel h rec hr _

theorem compileDirLevel (m d n : Nat) : BuilderWithin m d (compileDir m d n) := by
  induction n with
  | zero => intro q h; exact fallbackLevel h
  | succ n ih =>
    intro q h
    unfold compileDir
    apply chooseMenuLevel
    · intro x hx
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
      exact compileDigitDirLevel h _ ih a
    · exact fallbackLevel h

theorem launchBranchDirLevel (m d p : Nat) : Within (m+1) (launchBranchDir m d p) := by
  unfold launchBranchDir
  split
  · rename_i hp
    have hv := initialValid m d p hp
    apply Within.letIn
    · apply invokeLevel _ _ _ (contextLevel hv) (compileDirLevel m d (p+1) _ hv)
      exact ⟨portGroundLevel _,portRequestLevel (by omega),trivial⟩
    · exact observeLevel (Within.top (pf:=valueTypePF .out 0 (by decide)) (by simp [valueType,Ty.level]))
  · exact Within.tick (Within.num 0)

theorem boardReaderDirLevelTyped (m d : Nat) : LevelTyped (m+1) [] (boardReaderDir m d).term .nat := by
  change Within (m+1) (boardReaderDir m d)
  unfold boardReaderDir
  apply chooseMenuLevel
  · intro x hx
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
    exact launchBranchDirLevel m d p
  · exact Within.tick (Within.num 0)

#print axioms buildSealOperandCheck
#print axioms boardReaderDirLevelTyped
end Aperture.Graded.Port.DirectReader
