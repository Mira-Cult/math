import OrdinalAnalysisAdaptersPASchematic436.GraphZeroAssembly
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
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
theorem succPosArg {m:Nat}(xs:Fin m→PR k)(n u out:PR k)(i:Fin m):
    posEnv (tupleAppend xs (tupleThree n u out)) i.val=numeralAt (xs i):=by
  unfold posEnv
  rw [dite_eq_left (by omega),tupleAppendL _ _ i]
theorem succPosN {m:Nat}(xs:Fin m→PR k)(n u out:PR k):
    posEnv (tupleAppend xs (tupleThree n u out)) m=numeralAt n:=by
  unfold posEnv
  rw [dite_eq_left (by omega)]
  change numeralAt (tupleAppend xs (tupleThree n u out) ⟨m+(0:Fin 3).val,by omega⟩)=_
  rw [tupleAppendR _ _ (0:Fin 3)]
  rfl
theorem succPosU {m:Nat}(xs:Fin m→PR k)(n u out:PR k):
    posEnv (tupleAppend xs (tupleThree n u out)) (m+1)=numeralAt u:=by
  unfold posEnv
  rw [dite_eq_left (by omega)]
  change numeralAt (tupleAppend xs (tupleThree n u out) ⟨m+(1:Fin 3).val,by omega⟩)=_
  rw [tupleAppendR _ _ (1:Fin 3)]
  rfl
theorem succPosOut {m:Nat}(xs:Fin m→PR k)(n u out:PR k):
    posEnv (tupleAppend xs (tupleThree n u out)) (m+2)=numeralAt out:=by
  unfold posEnv
  rw [dite_eq_left (by omega)]
  change numeralAt (tupleAppend xs (tupleThree n u out) ⟨m+(2:Fin 3).val,by omega⟩)=_
  rw [tupleAppendR _ _ (2:Fin 3)]
  rfl

def succGraphProof {m:Nat}(b:PR m)(s:PR (m+2))(cert:Nat)(o:PR k)(xs:Fin m→PR k)
    (n u out c d:PR k):PR k :=
  let P:=graphNumeral (.recN b s) o (Fin.cases n xs) u
  let Q:=graphNumeral s o (Fin.cases u (Fin.cases n xs)) out
  let R:=graphNumeral (.recN b s) o (Fin.cases (inc n) xs) out
  let law:=fixedLawInstanceProof (graphSuccBody b s) cert o (tupleAppend xs (tupleThree n u out))
  mpProof Q R (mpProof P (mkImp Q R) law c) d

theorem succGraphProofValid {m:Nat}(b:PR m)(s:PR (m+2))(cert:Nat)(o:PR k)(xs:Fin m→PR k)(n u out c d:PR k)(v:Fin k→M)
    (hcert:test checkedPR cert (encodeFormula (graphSuccLaw b s))=1)
    (bound:lit (formCode (graphSuccLaw b s))<ₚ eval o v)
    (hc:VProof (eval c v) (eval (graphNumeral (.recN b s) o (Fin.cases n xs) u) v))
    (hd:VProof (eval d v) (eval (graphNumeral s o (Fin.cases u (Fin.cases n xs)) out) v)):
    VProof (eval (succGraphProof b s cert o xs n u out c d) v) (eval (graphNumeral (.recN b s) o (Fin.cases (inc n) xs) out) v) := by
  let args:=tupleAppend xs (tupleThree n u out)
  let E:=posEnv args
  let law:=fixedLawInstanceProof (graphSuccBody b s) cert o args
  have hl:=fixedLawInstanceValid (graphSuccBody b s) cert o args v hcert (graphSuccLawClosed b s) bound
  change VProof (eval law v) (eval (templateForm o E (graphSuccBody b s)) v) at hl
  rw [graphSuccInstanceEq _ _ _ _ _ (posEnvValid args v)] at hl
  have hA:(fun i:Fin m=>E i.val)=(fun i=>numeralAt (xs i)):=funext (succPosArg xs n u out)
  have hN:E m=numeralAt n:=succPosN xs n u out
  have hU:E (m+1)=numeralAt u:=succPosU xs n u out
  have hO:E (m+2)=numeralAt out:=succPosOut xs n u out
  unfold graphSuccInstance at hl
  rw [hA] at hl
  change posEnv args m=numeralAt n at hN
  change posEnv args (m+1)=numeralAt u at hU
  change posEnv args (m+2)=numeralAt out at hO
  simp only [hN,hU,hO] at hl
  let P:=graphNumeral (.recN b s) o (Fin.cases n xs) u
  let Q:=graphNumeral s o (Fin.cases u (Fin.cases n xs)) out
  let R:=graphNumeral (.recN b s) o (Fin.cases (inc n) xs) out
  have hP:(Fin.cases (numeralAt n) (fun i=>numeralAt (xs i)))=(fun j=>numeralAt (Fin.cases n xs j)):=by
    funext j;exact Fin.cases rfl (fun i=>rfl) j
  have hQ:(Fin.cases (numeralAt u) (Fin.cases (numeralAt n) (fun i=>numeralAt (xs i))))=(fun j=>numeralAt (Fin.cases u (Fin.cases n xs) j)):=by
    funext j;exact Fin.cases rfl (fun i=>Fin.cases rfl (fun l=>rfl) i) j
  rw [hQ,hP] at hl
  let R':=graphTemplate (.recN b s) o (Fin.cases (mkSucc (numeralAt n)) (fun i=>numeralAt (xs i))) (numeralAt out)
  have er:eval R' v=eval R v:=by
    unfold R R' graphNumeral
    apply graphTemplateCongr (.recN b s) o o
      (Fin.cases (mkSucc (numeralAt n)) (fun i=>numeralAt (xs i)))
      (fun i=>numeralAt (Fin.cases (inc n) xs i))
      (numeralAt out) (numeralAt out) v
    · intro j;refine Fin.cases ?_ (fun i=>?_) j
      · exact validSucc _ _ (numeralAtValid _ _)
      · exact numeralAtValid _ _
    · exact fun _=>numeralAtValid _ _
    · exact numeralAtValid _ _
    · exact numeralAtValid _ _
    · intro j;refine Fin.cases ?_ (fun i=>?_) j
      · exact (numeralSuccCode n v).symm
      · rfl
    · rfl
    · rfl
  have heq1:eval (mkImp Q R') v=eval (mkImp Q R) v:=
    impCodeCongr (p:=Q) (p':=Q) (q:=R') (q':=R) v rfl er
  have heq:eval (mkImp P (mkImp Q R')) v=eval (mkImp P (mkImp Q R)) v:=
    impCodeCongr (p:=P) (p':=P) (q:=mkImp Q R') (q':=mkImp Q R) v rfl heq1
  have ha:VProof (eval law v) (eval (mkImp P (mkImp Q R')) v):=hl
  have hh:VProof (eval law v) (eval (mkImp P (mkImp Q R)) v):=heq ▸ ha
  have hR:VForm (eval R v):=graphNumeralValid (.recN b s) o (Fin.cases (inc n) xs) out v
  have hp:=mpProofValid P (mkImp Q R) law c v hh hc (validImp _ _ v (proofRead hd).2.2 hR)
  have res:=mpProofValid Q R (mpProof P (mkImp Q R) law c) d v hp hd hR
  exact res
#print axioms succGraphProofValid
end PALogic.Schematic.Numeric
