import OrdinalAnalysisAdaptersPASchematic436.GraphCompAssembly
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.PRRepresentation
open L2Logic.L2 L2Logic.ACA0.Context
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate fixedLawInstanceProof templateForm
theorem basePosArg {m:Nat}(xs:Fin m→PR k)(out:PR k)(i:Fin m):
    posEnv (tupleAppend xs (tupleOne out)) i.val=numeralAt (xs i) := by
  unfold posEnv
  rw [dite_eq_left (by omega),tupleAppendL _ _ i]
theorem basePosOut {m:Nat}(xs:Fin m→PR k)(out:PR k):
    posEnv (tupleAppend xs (tupleOne out)) m=numeralAt out:=by
  unfold posEnv
  rw [dite_eq_left (by omega)]
  change numeralAt (tupleAppend xs (tupleOne out) ⟨m+(0:Fin 1).val,by omega⟩)=_
  rw [tupleAppendR _ _ (0:Fin 1)]
  rfl

def zeroGraphProof {m:Nat}(b:PR m)(s:PR (m+2))(cert:Nat)(o:PR k)(xs:Fin m→PR k)(out c:PR k):PR k :=
  let P:=graphNumeral b o xs out
  let Q:=graphNumeral (.recN b s) o (Fin.cases .zero xs) out
  mpProof P Q (fixedLawInstanceProof (graphZeroBody b s) cert o (tupleAppend xs (tupleOne out))) c

theorem zeroGraphProofValid {m:Nat}(b:PR m)(s:PR (m+2))(cert:Nat)(o:PR k)(xs:Fin m→PR k)(out c:PR k)(v:Fin k→M)
    (hcert:test checkedPR cert (encodeFormula (graphZeroLaw b s))=1)
    (bound:lit (formCode (graphZeroLaw b s))<ₚ eval o v)
    (hc:VProof (eval c v) (eval (graphNumeral b o xs out) v)):
    VProof (eval (zeroGraphProof b s cert o xs out c) v) (eval (graphNumeral (.recN b s) o (Fin.cases .zero xs) out) v) := by
  let args:=tupleAppend xs (tupleOne out)
  let E:=posEnv args
  let law:=fixedLawInstanceProof (graphZeroBody b s) cert o args
  have hl:=fixedLawInstanceValid (graphZeroBody b s) cert o args v hcert (graphZeroLawClosed b s) bound
  change VProof (eval law v) (eval (templateForm o E (graphZeroBody b s)) v) at hl
  rw [graphZeroInstanceEq _ _ _ _ _ (posEnvValid args v)] at hl
  have hA:(fun i:Fin m=>E i.val)=(fun i=>numeralAt (xs i)):=funext (basePosArg xs out)
  have hB:E m=numeralAt out:=basePosOut xs out
  unfold graphZeroInstance at hl
  rw [hA] at hl
  change posEnv args m=numeralAt out at hB
  rw [hB] at hl
  let P:=graphNumeral b o xs out
  let Q:=graphNumeral (.recN b s) o (Fin.cases .zero xs) out
  let R:=graphTemplate (.recN b s) o (Fin.cases mkZero (fun i=>numeralAt (xs i))) (numeralAt out)
  have hQ:eval R v=eval Q v:=by
    unfold R Q graphNumeral
    apply graphTemplateCongr (.recN b s) o o
      (Fin.cases mkZero (fun i=>numeralAt (xs i)))
      (fun i=>numeralAt (Fin.cases (.zero:PR k) xs i))
      (numeralAt out) (numeralAt out) v
    · intro j;refine Fin.cases ?_ (fun i=>?_) j
      · exact validZero _
      · exact numeralAtValid _ _
    · exact fun _=>numeralAtValid _ _
    · exact numeralAtValid _ _
    · exact numeralAtValid _ _
    · intro j;refine Fin.cases ?_ (fun i=>?_) j
      · exact (numeralZeroCode v).symm
      · rfl
    · rfl
    · rfl
  have heq:eval (mkImp P R) v=eval (mkImp P Q) v:=
    impCodeCongr (p:=P) (p':=P) (q:=R) (q':=Q) v rfl hQ
  have ha:VProof (eval law v) (eval (mkImp P R) v):=hl
  have hh:VProof (eval law v) (eval (mkImp P Q) v):=heq ▸ ha
  have res:=mpProofValid P Q law c v hh hc (graphNumeralValid (.recN b s) o (Fin.cases .zero xs) out v)
  exact res

#print axioms zeroGraphProofValid
end PALogic.Schematic.Numeric
