import SourceProofTransport.Source.StockGroundSource

/-! Private unrun symbolic corollaries for the exact Comp and Ind
intermediate ground-scope assertions. No concrete decision. -/
namespace StockGroundApplications
open Z3Source RichGentzen StockGroundTarget StockGroundSource

theorem enterAcross (ν : Names) (r s : SortTy) (hne : r ≠ s) :
    enter (enter ν r) s =
      insertName (fun t i => (enter ν s t i).up 1) r 0 (.slot 1) := by
  funext t i
  by_cases hr : t = r
  · subst t
    cases i with
    | zero => simp [enter,insertName,hne,E.up]
    | succ i =>
      simpa [enter,insertName,hne] using (upUp (ν r i) 0 0 (Nat.zero_le _)).symm
  · by_cases hs : t = s
    · subst t
      have hsr : s ≠ r := Ne.symm hne
      cases i with
      | zero => simp [enter,insertName,hsr,E.up]
      | succ i =>
        simpa [enter,insertName,hsr] using (upUp (ν s i) 0 0 (Nat.zero_le _)).symm
    · simpa [enter,insertName,hr,hs] using (upUp (ν t i) 0 0 (Nat.zero_le _)).symm

theorem formAcross (ν : Names) (r s : SortTy) (hne : r ≠ s) (χ : Fm) :
    form (enter (enter ν r) s) (χ.lift r 0) = (form (enter ν s) χ).up 1 := by
  rw [enterAcross ν r s hne,formLift]
  exact (formUp (enter ν s) 1 χ).symm

theorem compAuthoredShift (ν : Names) (s : SortTy) (χ : Fm) :
    form (enter (enter ν (.set s)) s) (χ.lift (.set s) 0) =
      (form (enter ν s) χ).up 1 := by
  apply formAcross
  intro e
  have h := congrArg SortTy.level e
  simp only [SortTy.level] at h
  omega

theorem insertSucc (ν : Names) (a : E) :
    insertName (insertName ν .nat 0 a) .nat 0 (.succ a) =
      insertName (insertName ν .nat 0 (.succ a)) .nat 1 a := by
  funext t i
  by_cases e : t = .nat
  · subst t
    cases i with
    | zero => simp [insertName]
    | succ j =>
      cases j with
      | zero => simp [insertName]
      | succ j => simp [insertName]
  · simp [insertName,e]

theorem indSuccGround (ν : Names) (h : ∀ s i, ClosedAt 0 (ν s i)) (a : E)
    (ha : ClosedAt 0 a) (φ : Fm) :
    E.plug a 0 (form (enter ν .nat) φ.substSucc) =
      E.plug (.succ a) 0 (form (enter ν .nat) φ) := by
  have hs : ClosedAt 0 (.succ a) := ha
  rw [formOpen ν h .nat a ha φ.substSucc,formOpen ν h .nat (.succ a) hs φ]
  unfold Fm.substSucc
  let p := Tm.num (.succ (.var 0))
  change form (insertName ν .nat 0 a) ((φ.lift .nat 1).subst .nat 0 p) = _
  rw [formSubst (insertName ν .nat 0 a) (s := .nat) 0 p (φ.lift .nat 1) rfl]
  have e : obj (insertName ν .nat 0 a) p = .succ a := by
    simp [p,obj,num,insertName]
  rw [e,insertSucc,formLift]

end StockGroundApplications
