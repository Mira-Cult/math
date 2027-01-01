import OrdinalAnalysisAdaptersPAClockReflection436.SourceAgreementSubstitution
import OrdinalAnalysisAdaptersPAModel436.RosterSubstitution
import OrdinalAnalysisAdaptersPAClockReflection436.MaskedAgreement
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem maskedRowSubstitution (mask:PR 2)(o e f i x u:M)
    (he:VTerm e)(hu:VTerm u)(hx:x≤ₚo)(hi:x≠i):
    at2 formSubPR (G (at2 (maskedRowFormula mask) i (pairN (pairN o e) f))) (pairN x (G u))=
      G (at2 (maskedRowFormula mask) i
        (pairN (pairN o (eval (substTermCode (.proj 0) (.proj 1) (.proj 2)) (push x (push u (push e Fin.elim0))))) f)) := by
  rw [maskedRowRead,maskedRowRead]
  by_cases hm:at2 mask i f=Z
  · rw [hm,condZ,condZ,rawEq,rawZero]
    rw [subAtom _ _ _ _ (Or.inl rfl),PALogic.Spec.PA.NumericSyntax.Model.subZero]
  · rw [condNZ hm,condNZ hm]
    let v:=push o (push i (push e (push x (push u Fin.elim0))))
    let op:PR 5:=.proj 0
    let ip:PR 5:=.proj 1
    let ep:PR 5:=.proj 2
    let xp:PR 5:=.proj 3
    let up:PR 5:=.proj 4
    have ho:eval op v=o:=by rw [Equations.proj];rfl
    have h_i:eval ip v=i:=by rw [Equations.proj];rfl
    have h_e:eval ep v=e:=by rw [Equations.proj];rfl
    have h_x:eval xp v=x:=by rw [Equations.proj];rfl
    have h_u:eval up v=u:=by rw [Equations.proj];rfl
    have ep':VTerm (eval (substTermCode xp up ep) v):=substTermCodeValid _ _ _ _ (h_u.symm ▸ hu) (h_e.symm ▸ he)
    have hsub:=lookupGraphSubstitution op ip ep xp up v (h_e.symm ▸ he) (h_u.symm ▸ hu) (by rw [h_x,ho];exact hx) (by rw [h_x,h_i];exact hi)
    have esub:eval (substTermCode xp up ep) v=eval (substTermCode (.proj 0) (.proj 1) (.proj 2)) (push x (push u (push e Fin.elim0))):=by
      apply canonicalTermEq ep' (substTermCodeValid _ _ _ _ (by rw [Equations.proj];exact hu) (by rw [Equations.proj];exact he))
      rw [substTermCodeRaw,substTermCodeRaw,h_e,h_x,h_u,Equations.proj,Equations.proj,Equations.proj]
      rfl
    rw [←agreementRowCross op (substTermCode xp up ep) ip v ep'] at hsub
    have aa:=agreementRowCross op ep ip v (h_e.symm ▸ he)
    have hr:=congrArg G hsub
    rw [rawSubst,←aa,ho,h_i,h_e,h_x,h_u,esub] at hr
    exact hr

theorem maskedRowSubstitutionSafe (mask:PR 2)(o e f i x u:M)
    (he:VTerm e)(hu:VTerm u)(hlo:∀y,o<ₚy→at2 varPR (G u) y=Z):
    at2 safePR (G (at2 (maskedRowFormula mask) i (pairN (pairN o e) f))) (pairN x (G u))≠Z:=by
  rw [maskedRowRead]
  by_cases hm:at2 mask i f=Z
  · rw [hm,condZ,rawEq,rawZero,safeAtom _ _ _ _ (Or.inl rfl)]
    exact Equations.nz _
  · rw [condNZ hm]
    let v:=push o (push i (push e (push x (push u Fin.elim0))))
    let op:PR 5:=.proj 0
    let ip:PR 5:=.proj 1
    let ep:PR 5:=.proj 2
    let xp:PR 5:=.proj 3
    let up:PR 5:=.proj 4
    have ho:eval op v=o:=by rw [Equations.proj];rfl
    have hi:eval ip v=i:=by rw [Equations.proj];rfl
    have h_e:eval ep v=e:=by rw [Equations.proj];rfl
    have hx:eval xp v=x:=by rw [Equations.proj];rfl
    have h_u:eval up v=u:=by rw [Equations.proj];rfl
    have hlow:LowTerm op up v:=by unfold LowTerm;rw [ho,h_u];exact ⟨hu,hlo⟩
    have hc:=agreementRowCross op ep ip v (h_e.symm ▸ he)
    rw [ho,hi,h_e] at hc
    change at2 agreementRowFormula i (pairN o e)=_ at hc
    rw [hc] 
    have h:=lookupGraphSubstitutionSafe op ip ep xp up v hlow
    rw [hx,h_u] at h
    exact h
/-- The whole literal agreement context can be instantiated at a fresh
environment variable even when its support roster has nonstandard length. -/
theorem maskedContextRawSubstitution (mask:PR 2)(o e n f x u:M)
    (he:VTerm e)(hu:VTerm u)(hx:x≤ₚo)(fresh:n≤ₚx):
    at2 formSubPR (G (at2 (maskedFormula mask) n (pairN (pairN o e) f))) (pairN x (G u))=
      G (at2 (maskedFormula mask) n
        (pairN (pairN o (eval (substTermCode (.proj 0) (.proj 1) (.proj 2)) (push x (push u (push e Fin.elim0))))) f)):=by
  rw [maskedFormulaRead,maskedFormulaRead]
  apply rosterRawSubstitution
  intro j hj
  unfold maskedRows
  rw [rowAt _ _ _ _ hj,rowAt _ _ _ _ hj,maskedRowField,maskedRowField]
  apply maskedRowSubstitution _ _ _ _ _ _ _ he hu hx
  intro h
  have hlt:=(reverseIndex n j hj).1
  -- The actual row index is smaller than n, so cannot equal the fresh name.
  rw [←h] at hlt
  exact notLT _ (leTrans hlt fresh)

theorem maskedContextRawSubstitutionSafe (mask:PR 2)(o e n f x u:M)
    (he:VTerm e)(hu:VTerm u)(hlo:∀y,o<ₚy→at2 varPR (G u) y=Z):
    at2 safePR (G (at2 (maskedFormula mask) n (pairN (pairN o e) f))) (pairN x (G u))≠Z:=by
  rw [maskedFormulaRead]
  apply rosterSubstitutionSafe
  intro j hj
  unfold maskedRows
  rw [rowAt _ _ _ _ hj,maskedRowField]
  exact maskedRowSubstitutionSafe _ _ _ _ _ _ _ he hu hlo
#print axioms maskedRowSubstitution
#print axioms maskedRowSubstitutionSafe
#print axioms maskedContextRawSubstitution
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
