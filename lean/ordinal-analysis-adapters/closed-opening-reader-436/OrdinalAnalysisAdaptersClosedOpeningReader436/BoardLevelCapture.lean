import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLevelContext
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

theorem padPoolLevel {k : Nat} {Γ : List Ty} {es : List Entry} (p : PoolArgs Γ es) (z : Nat)
    (h : ∀ a, Entry.val a∈es → a.fits z) (hp : PoolWithin k p) : PoolWithin k (padPool p z h) := by
  induction p with
  | nil => trivial
  | dead ps ih => exact ih _ hp
  | port x f ps ih => exact ⟨Within.app (Within.appendEnv (padLevel _ _ _ hp.1.atLevel.2) _) hp.1,
      Within.app (Within.appendEnv (padLevel _ _ _ hp.2.1.atLevel.2) _) hp.2.1,ih _ hp.2.2⟩
  | val x ps ih => exact ⟨Within.app (Within.appendEnv (padLevel _ _ _ hp.1.atLevel.2) _) hp.1,ih _ hp.2⟩

theorem freezePoolLevel {k : Nat} {Γ : List Ty} {es : List Entry} (p : PoolArgs Γ (es.map Entry.raise))
    (hp : PoolWithin k p) : PoolWithin k (freezePool p) := by
  induction es with
  | nil => cases p; trivial
  | cons e es ih =>
    cases e with
    | dead => cases p with | dead p => exact ih p hp
    | port => cases p with | port x f p => exact ih p hp.2.2
    | val a =>
      cases a <;> cases p with
      | val x p =>
        first | exact ⟨hp.1,ih p hp.2⟩ | exact ih p hp.2

theorem openPoolReadLevel {q : Plan} {m d : Nat} (h : q.valid m d) : ReadWithin (m+1) (openPoolRead h) := by
  intro i A hi
  unfold openPoolRead
  apply Within.var
  obtain ⟨a,ha,eq⟩:=List.mem_map.mp (poolTypesRaise q.pool q.depth (poolFits h) ▸ List.mem_of_getElem? hi)
  subst A
  rw [typeRenLevel]
  exact contextLevel h a (List.mem_append_left _ ha)

theorem openDefaultsReadLevel {q : Plan} {m d : Nat} (h : q.valid m d) : ReadWithin (m+1) (openDefaultsRead h) := by
  intro i A hi
  have hl : A.level≤m+1 := by
    obtain ⟨j,_,eq⟩:=List.mem_map.mp (List.mem_of_getElem? hi)
    subst A; simp [Ty.level]
  unfold openDefaultsRead
  split <;> exact Within.var hl

theorem raisedCaptureLevel {q : Plan} {m d : Nat} (h : q.valid m d) (B : Form) : ArgsWithin (m+1) (raisedCapture h B) := by
  unfold raisedCapture
  apply argsAppendLevel
  · apply poolArgsLevel
    apply padPoolLevel
    apply poolReadLevel; exact openPoolReadLevel h
  · exact argsReadLevel _ _ (openDefaultsReadLevel h)

theorem frozenCaptureLevel {q : Plan} {m d : Nat} (h : q.valid m d) (B : Form) : ArgsWithin (m+1) (frozenCapture h B) := by
  unfold frozenCapture
  apply argsAppendLevel
  · apply poolArgsLevel
    apply freezePoolLevel
    apply padPoolLevel
    apply poolReadLevel; exact openPoolReadLevel h
  · exact argsReadLevel _ _ (openDefaultsReadLevel h)

#print axioms raisedCaptureLevel
#print axioms frozenCaptureLevel
end Aperture.Graded.Port.DirectReader
