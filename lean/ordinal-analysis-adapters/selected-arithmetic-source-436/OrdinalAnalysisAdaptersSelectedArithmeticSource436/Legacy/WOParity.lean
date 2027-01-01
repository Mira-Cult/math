import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.WORaw
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ArithmeticCalculusL2.Named
open ArithmeticCalculusL2.Scoped L2Logic.L2 L2Logic.ACA0.Context
open Aperture.Bridge
open PALogic.Spec.PA (Term)

theorem legacyWOTotalParity (p : PR 2) {r : Nat} (σ : Nat→Fin r) :
    formula (n:=0) (fun _=>.zero) σ (legacyWO p)=(legacyScopedWO p r).normalize := by
  let ρ : Nat→N 0:=fun _=>.zero
  let e:=numUp (numUp (numUp ρ 0) 1) 2
  let s:=setUp σ 1
  let xs : Fin 2→Term:=Fin.cases (.var 2) (Fin.cases (.var 1) Fin.elim0)
  have hx : ∀ i v,v∈(xs i).vars→v<3 := by
    intro i v hv
    cases i using Fin.cases with
    | zero=>simp [xs,Term.vars] at hv;omega
    | succ i=>cases i using Fin.cases with
      | zero=>change v∈(Term.var 1).vars at hv; simp [Term.vars] at hv;omega
      | succ i=>exact Fin.elim0 i
  have h:=namedLegacyParity p 3 2 xs (.num 1) e s hx (by intro v hv;contradiction)
  have ev : (fun j=>number e (xs j))= (Fin.cases (.atN 0) (Fin.cases (.atN 1) Fin.elim0) : Fin 2→N 3) := by
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>exact Fin.elim0 j
  rw [ev] at h
  simp only [legacyWO,legacyWOTotal,legacyWOUnique,legacyWOFailure,legacyScopedWO,Form.and,Form.ex0,formula,F.normalize]
  rw [show formula e s (legacyRepAt 3 2 p xs (.num 1))=
    (legacyScopedRep (r:=r+1) p (Fin.cases (.atN 0) (Fin.cases (.atN 1) Fin.elim0)) (.succ .zero)).normalize from h]
  rfl

theorem legacyWOClosedParity (p : PR 2) :
    (closedForm (legacyWO p) (legacyWOFreeSet p)).real=((legacyScopedWO p 0).normalize).real := by
  unfold closedForm F.real
  rw [partialRun]
  have e : (lexical (legacyWO p) (fun _=>.zero) (fun X h=>Fin.succ (False.elim (by rw [legacyWOFreeSet] at h; exact List.not_mem_nil h)))) = formula (n:=0) (fun _=>.zero) (fun _=>(0:Fin 1)) (legacyWO p) := by
    rw [←partialAgrees]
    congr 1
    funext X h
    exfalso
    rw [legacyWOFreeSet] at h
    exact List.not_mem_nil h
  rw [e,legacyWOTotalParity,← F.normalizeRun,legacyWOSetRun]

theorem legacyWORawDerives (p : PR 2)
    (d : L2Logic.ACA0.Derives (fun _=>False) (legacyWO p)) :
    Nonempty (ArithmeticCalculusL2.Checked [0,0] [] [WO (Aperture.Formula.formula p)]) := by
  obtain ⟨q⟩:=aca0 d (n:=0) (r:=1) (fun _=>.zero) (fun _=>0)
  rw [legacyWOTotalParity] at q
  let z := eqvApply (eqvSym (normalizeEquivalent (legacyScopedWO p 1))) q
  have h : (legacyScopedWO p 0).real=legacyScopedWO p 1:=legacyWOSetRun p Fin.succ
  let w : Typed [] (legacyScopedWO p 0).real := h.symm ▸ z
  have t := closeSet (legacyScopedWO p 0).wf (by simpa only [Typed,List.map_nil,F.rawReal] using w)
  rw [legacyScopedWORaw] at t
  exact ⟨t⟩

#print axioms legacyWOTotalParity
#print axioms legacyWOClosedParity
#print axioms legacyWORawDerives
end ArithmeticCalculusL2.Named
