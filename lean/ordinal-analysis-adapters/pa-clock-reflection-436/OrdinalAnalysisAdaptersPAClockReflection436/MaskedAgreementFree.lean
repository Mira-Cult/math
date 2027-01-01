import OrdinalAnalysisAdaptersPAClockReflection436.MaskedAgreement
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- General source conjunction absence: each row is literally verified
free of z, hence the generated (possibly model-nonstandard) conjunction
is too. This is a QF induction on the actual numerical constructor. -/
theorem rosterFreeAbsent (g rows n z:M)
    (h:∀i,i<ₚn→at2 freePR (G (F (at2 wordGetDPR i rows))) z=Z):
    at2 freePR (G (rosterFormula g rows n)) z=Z := by
  have all:∀m:M,m≤ₚn→at2 freePR (G (rosterFormula g rows m)) z=Z:=by
    apply Aperture.PRA.Model.induction (fun m=>m≤ₚn→at2 freePR (G (rosterFormula g rows m)) z=Z)
      (by unfold rosterFormula LEq;pra_matrix)
    · intro _
      unfold rosterFormula at2 rosterCompile rosterBase
      rw [Equations.recZ,pairE,fstPair,rawEq,rawZero]
      change at2 freePR (pairN (lit 0) (pairN (pairN (lit 1) Z) (pairN (lit 1) Z))) z=Z
      rw [freeAtom _ _ _ _ (Or.inl rfl),varZero,condZ]
    · intro m ih hm
      have hp:=ih (leTrans (leStep m) hm)
      have hq:=h m hm
      rw [rosterFormulaSucc]
      change at2 freePR (G (eval (mkAnd (.proj 0) (.proj 1)) (push (rosterFormula g rows m)
        (push (F (at2 wordGetDPR m rows)) Fin.elim0)))) z=Z
      unfold mkAnd
      rw [rawNeg,freeNeg,rawImp,freeImp,rawNeg,freeNeg,Equations.proj,Equations.proj]
      change cond (at2 freePR (G (rosterFormula g rows m)) z) (at2 freePR (G (F (at2 wordGetDPR m rows))) z) (S Z)=Z
      rw [hp,hq,condZ]
  exact all n (leR n)

theorem maskedRowAbsent (mask:PR 2)(o e f i z:M)
    (he:at2 varPR (G e) z=Z)(hz:at2 mask z f=Z):
    at2 freePR (G (at2 (maskedRowFormula mask) i (pairN (pairN o e) f))) z=Z := by
  rw [maskedRowRead]
  by_cases h:at2 mask i f=Z
  · rw [h,condZ,rawEq,rawZero]
    change at2 freePR (pairN (lit 0) (pairN (pairN (lit 1) Z) (pairN (lit 1) Z))) z=Z
    rw [freeAtom _ _ _ _ (Or.inl rfl),varZero,condZ]
  · rw [condNZ h]
    have hne:z≠i:=fun e=>h (e ▸ hz)
    let v:=push i (push (pairN o e) Fin.elim0)
    let ix:PR 2:=.proj 0
    let ep:=one second (.proj (1:Fin 2))
    let op:=one first (.proj (1:Fin 2))
    change at2 freePR (G (eval (lookupGraph op ix ep (mkVar ix)) v)) z=Z
    unfold lookupGraph
    apply graphTemplateAbsent
    · intro j
      refine Fin.cases ?_ (fun _=>?_) j
      · simp only [Fin.cases_zero,numeralAtRaw,numeralNoVar]
      · change at2 varPR (G (eval ep v)) z=Z;rw [oneE,Equations.proj,gE]
        change at2 varPR (G (G (pairN o e))) z=Z
        rw [sndPair];exact he
    · rw [rawVar]
      change at2 varPR (pairN Z (eval ix v)) z=Z
      rw [Equations.proj]
      change at2 varPR (pairN Z i) z=Z
      rw [varVar,ite_eq_right hne]

/-- The support mask excludes z from every source row except a trivial
reflexivity row. In particular the parent binder variable is absent
from the exact source context, enabling literal all/ex introduction. -/
theorem maskedFormulaAbsent (mask:PR 2)(o e f n z:M)
    (he:at2 varPR (G e) z=Z)(hz:at2 mask z f=Z):
    at2 freePR (G (at2 (maskedFormula mask) n (pairN (pairN o e) f))) z=Z := by
  rw [maskedFormulaRead]
  apply rosterFreeAbsent
  intro i hi
  unfold maskedRows
  rw [rowAt _ _ _ _ hi,maskedRowField]
  exact maskedRowAbsent _ _ _ _ _ _ he hz
#print axioms maskedFormulaAbsent
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
