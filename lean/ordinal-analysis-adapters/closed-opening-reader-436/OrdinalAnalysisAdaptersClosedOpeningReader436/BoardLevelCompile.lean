import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLevelCapture
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked Aperture.Graded

def BuilderWithin (m d : Nat) (rec : Builder m d) : Prop := ∀ q h, Within (m+1) (rec q h)

theorem fallbackLevel {q : Plan} {m d : Nat} (h : q.valid m d) : Within (m+1) (fallback h) :=
  defaultValLevel _ _ _ _ _ (goalLevel h) (canonicalDefaultsLevel h)

theorem bindBranchLevel {q : Plan} {m d : Nat} (h : q.valid m d) (rec : Builder m d) (hr : BuilderWithin m d rec) : Within (m+1) (bindBranch h rec) := by
  unfold bindBranch
  split
  · rename_i a b he
    split
    · rename_i hv
      apply Within.castType
      apply bindArrowLevel _ _ _ _ _ _ (he ▸ goalLevel h)
      exact hr _ hv
    · exact fallbackLevel h
  · rename_i b he
    split
    · rename_i hv
      apply Within.castType
      apply bindClosedLevel _ _ _ _ (he ▸ goalLevel h)
      exact invokeLevel _ _ _ (contextLevel hv) (hr _ hv) (raisedCaptureLevel h b)
    · exact fallbackLevel h
  · rename_i b he
    split
    · rename_i hv
      apply Within.castType
      apply bindFoldLevel _ _ _ _ _ (he ▸ goalLevel h)
      exact invokeLevel _ _ _ (contextLevel hv) (hr _ hv) (frozenCaptureLevel h b)
    · exact fallbackLevel h
  · exact fallbackLevel h

theorem feedBranchLevel {q : Plan} {m d : Nat} (h : q.valid m d) (rec : Builder m d) (hr : BuilderWithin m d rec) (D : Form) : Within (m+1) (feedBranch h rec D) := by
  unfold feedBranch
  split
  · rename_i hd
    split
    · rename_i hf
      exact feedTermLevel _ _ _ _ _ _ _ (hr _ hf) (hr _ hd)
    · exact fallbackLevel h
  · exact fallbackLevel h

theorem sealBranchDirLevel {q : Plan} {m d : Nat} (h : q.valid m d) (rec : Builder m d) (hr : BuilderWithin m d rec) (F D : Form)
    (hD : (valueType D).level≤m+1) : Within (m+1) (sealBranchDir h rec F D) := by
  unfold sealBranchDir
  split
  · rename_i hd
    have hdd := defaultValLevel D q.depth hd _ _ hD (canonicalDefaultsLevel h)
    split
    · rename_i hf
      split
      · rename_i b
        split
        · rename_i he
          apply Within.castType
          exact sealClosedDirLevel _ _ _ _ _ _ _ _ (hr _ (by assumption)) hdd (he ▸ goalLevel h)
        · exact fallbackLevel h
      · rename_i b
        split
        · rename_i he
          apply Within.castType
          exact sealFoldDirLevel _ _ _ _ _ _ _ _ _ (hr _ (by assumption)) hdd (he ▸ goalLevel h)
        · exact fallbackLevel h
      · exact fallbackLevel h
    · exact fallbackLevel h
  · exact fallbackLevel h

theorem replayOpenedLevel {k : Nat} {Γ : List Ty} (b : Form) (z : Nat) (hz : 0<z)
    (hb : b.fits 1) (hp : b.fits z) (F : Form) (hf : F.fits z) (eq : valueType F=.all (.arr X (valueType b)))
    (f : Checked Γ (valueType F)) (dd : Checked Γ X) (hi : Within k f) (hj : Within k dd)
    (hl : (valueType b).level≤k) : Within k (replayOpened b z hz hb hp F hf eq f dd) := by
  have hF := hi.atLevel.2
  have hP := padLevel F z hf hF
  have hB := padLevel b z hp hl
  have hR : (valueType (Form.plug (.slot 0) b)).level≤k := (plugSelf b hb).symm ▸ hl
  unfold replayOpened
  apply Within.letIn hi
  apply Within.tick
  apply Within.letIn
  · apply Within.castType
    apply openingLevel _ _ _ _ _ _ _ _ _ (Within.weaken hj _) hR
    exact Within.castType eq (Within.app (Within.appendEnv hP _) (Within.top (pf:=valueTypePF F z hf) hF))
  · exact Within.tick (Within.app (Within.appendEnv hB _) (Within.top (pf:=valueTypePF b z hp) hl))

theorem replayBranchLevel {q : Plan} {m d : Nat} (h : q.valid m d) (rec : Builder m d) (hr : BuilderWithin m d rec) (F : Form) : Within (m+1) (replayBranch h rec F) := by
  unfold replayBranch
  split
  · rename_i hz
    have hdd := canonicalDefaultsLevel h ⟨0,hz⟩
    split
    · rename_i hf
      split
      · rename_i b
        split
        · rename_i he
          apply Within.castType
          exact replayOpenedLevel _ _ _ _ _ _ _ _ _ _ (hr _ (by assumption)) hdd (he ▸ goalLevel h)
        · exact fallbackLevel h
      · rename_i b
        split
        · rename_i he
          apply Within.castType
          exact replayOpenedLevel _ _ _ _ _ _ _ _ _ _ (hr _ (by assumption)) hdd (he ▸ goalLevel h)
        · exact fallbackLevel h
      · exact fallbackLevel h
    · exact fallbackLevel h
  · exact fallbackLevel h

#print axioms bindBranchLevel
#print axioms sealBranchDirLevel
#print axioms replayBranchLevel
end Aperture.Graded.Port.DirectReader
