import GradedClocks.Internal.ApertureFormula

namespace Aperture.Formula
open Z3Source Bridge

def TermOK (n : Nat) (t : NumTm) := t.wf [n,0,0] = true
def FormOK (n r : Nat) (t : Fm) := t.wf [n,r,0] = true
variable {n r m : Nat} {t u : NumTm} {a b : Fm}

theorem numWf (h : TermOK n t) : t.wf [n,r,0] = true := by
  unfold TermOK at h
  induction t <;> simp_all [NumTm.wf,Ctx.allows,Ctx.depth,SortTy.level]

theorem varOK {i : Nat} (hi : i < n) : TermOK n (.var i) := by
  exact decide_eq_true hi

theorem shiftOK (h : TermOK n t) (m : Nat) : TermOK (n+m) (shift m t) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [shift]
    generalize shift m t = z at ih ⊢
    clear h
    unfold TermOK at *
    induction z <;> simp_all [NumTm.wf,NumTm.lift,Ctx.allows,Ctx.depth,SortTy.level] <;> omega

theorem eqOK (ht : TermOK n t) (hu : TermOK n u) : FormOK n r (.eqN t u) := by
  unfold FormOK Fm.eqN
  simp [Fm.wf,Tm.has,Tm.wf,Tm.ty,Ctx.allows,SortTy.level,numWf ht,numWf hu]

theorem graphOK (ht : TermOK n t) (hu : TermOK n u) : FormOK n (r+1) (graph t u) := by
  simp [FormOK,graph,Fm.memN,Fm.wf,Tm.has,Tm.wf,Tm.ty,Ctx.allows,Ctx.depth,
    SortTy.level,NumTm.wf,numWf ht,numWf hu]

theorem both (h : FormOK n r a) (k : FormOK n r b) : FormOK n r (.and a b) :=
  Bool.and_eq_true_iff.mpr ⟨h,k⟩
theorem implies (h : FormOK n r a) (k : FormOK n r b) : FormOK n r (.imp a b) :=
  Bool.and_eq_true_iff.mpr ⟨h,k⟩
theorem allN (h : FormOK (n+1) r a) : FormOK n r (.all .nat a) := h
theorem allR (h : FormOK n (r+1) a) : FormOK n r (.all .real a) := h

theorem exVecOK (h : FormOK (n+m) r a) : FormOK n r (exVec m a) := by
  induction m generalizing a with
  | zero => exact h
  | succ m ih => exact ih (a := .ex .nat a) h

theorem conjOK {f : Fin m → Fm} (h : ∀ i, FormOK n r (f i)) :
    FormOK n r (conjunction m f) := by
  induction m with
  | zero => rfl
  | succ m ih => exact both (h 0) (ih fun i => h i.succ)

theorem representOK (p : PR m) {xs : Terms m}
    (hx : ∀ i, TermOK n (xs i)) (hy : TermOK n t) :
    FormOK n r (represent p xs t) := by
  induction p generalizing n r t with
  | zero => exact eqOK hy rfl
  | succ => exact eqOK hy (hx 0)
  | proj i => exact eqOK hy (hx i)
  | @comp n' m f gs hf hg =>
    rw [represent]
    apply exVecOK
    apply both
    · exact conjOK fun i => hg i (fun j => shiftOK (hx j) _) (varOK (by omega))
    · exact hf (fun i => varOK (by omega)) (shiftOK hy m)
  | @recN m base step hb hs =>
    rw [represent]
    apply allR
    apply implies
    · apply both
      · apply allN
        apply implies
        · exact hb (fun i => shiftOK (hx i.succ) 1) (varOK (by omega))
        · exact graphOK rfl (varOK (by omega))
      · apply allN
        apply allN
        apply allN
        apply implies
        · apply both
          · exact graphOK (varOK (by omega)) (varOK (by omega))
          · apply hs _ (varOK (by omega))
            intro i
            cases i using Fin.cases with
            | zero => exact varOK (by omega)
            | succ j =>
              cases j using Fin.cases with
              | zero => exact varOK (by omega)
              | succ k => exact shiftOK (hx k.succ) 3
        · exact graphOK (varOK (by omega)) (varOK (by omega))
    · exact graphOK (hx 0) hy

theorem closedWO (p : PR 2) : (WO (formula p)).wf Ctx.z3 = true := by
  have ok : FormOK 3 1 (formula p) := by
    unfold formula
    refine representOK p ?_ ?_
    case refine_2 => rfl
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  change FormOK 0 0 (WO (formula p))
  apply allR
  apply implies
  · rfl
  · exact both (n := 3) (r := 1) (a := graph (.var 2) (.var 1))
      (b := .and (graph (.succ (.var 2)) (.var 0)) (.neg (formula p))) rfl
      (both rfl ok)

#print axioms closedWO
end Aperture.Formula

