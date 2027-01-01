import OrdinalAnalysisAdaptersPAModel436.NumeralArithmeticProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

def numNeqFormula {k:Nat}(a b:PR k):PR k := mkNeg (mkEq (numeralAt a) (numeralAt b))
theorem numNeqFormulaValue (a b:PR k)(v:Fin k→M):
    eval (numNeqFormula a b) v=at2 (numNeqFormula (.proj 0) (.proj 1)) (eval a v) (eval b v) := by
  unfold numNeqFormula at2
  simp only [mkNeg,mkEq,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,sndPair,eq,binModel,rawModel,numeralAt,oneE,Equations.proj]
  rfl

def neqPosBase : PR 1 := pa1Proof (numeralAt (one pred (.proj 0)))
def neqPosStep : PR 3 :=
  neqSuccCode (numeralAt (add (.proj 2) (.proj 1))) (numeralAt (.proj 1)) (.proj 0)
def neqPosCourse : PR 2 := .recN neqPosBase neqPosStep

theorem neqPosCourseValid (d b:M)(hd:d≠Z):
    VProof (at2 neqPosCourse b d) (at2 (numNeqFormula (.proj 0) (.proj 1)) (d ⊕ₚ b) b) := by
  apply Aperture.PRA.Model.induction
    (fun b=>VProof (at2 neqPosCourse b d) (at2 (numNeqFormula (.proj 0) (.proj 1)) (d ⊕ₚ b) b))
    (by unfold VProof Aperture.PRA.plusM;pra_matrix)
  · rcases casesZS d with h|⟨j,rfl⟩
    · exact False.elim (hd h)
    · unfold neqPosCourse at2
      rw [Equations.recZ]
      let v:=push (S j) Fin.elim0
      let t:=numeralAt (one pred (.proj (0:Fin 1)))
      have h:=pa1ProofValid t v (numeralAtValid _ v)
      change VProof (eval (pa1Proof t) v) _
      have ht:eval (mkSucc t) v=eval (numeralAt (.proj 0)) v:=by
        unfold t
        rw [←numeralSuccCode]
        simp only [numeralAt,oneE,incE,Equations.proj,predE]
        change at1 numeralCanonical (S (P (S j)))=_
        rw [predS]
        rfl
      have hz:=numeralZeroCode (M:=M) v
      have eq:eval (mkNeg (mkEq (mkSucc t) mkZero)) v=eval (numNeqFormula (.proj 0) .zero) v:=by
        unfold numNeqFormula
        simp only [mkNeg,mkEq,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,sndPair,eq,binModel,rawModel,ht,hz]
      rw [numNeqFormulaValue,Equations.proj,Equations.zero] at eq
      change _=at2 (numNeqFormula (.proj 0) (.proj 1)) (S j) Z at eq
      have ez:S j ⊕ₚ Z=S j:=by rw [addComm,addZero]
      change VProof _ (at2 (numNeqFormula (.proj 0) (.proj 1)) (S j ⊕ₚ Z) Z)
      rw [ez,←eq];exact h
  · intro b ih
    let v:=push (at2 neqPosCourse b d) (push b (push d Fin.elim0))
    let t:=numeralAt (add (.proj (2:Fin 3)) (.proj 1))
    let u:=numeralAt (.proj (1:Fin 3))
    have hprev:VProof (eval (.proj (0:Fin 3)) v) (eval (mkNeg (mkEq t u)) v):=by
      rw [Equations.proj]
      change VProof (at2 neqPosCourse b d) (eval (numNeqFormula (add (.proj 2) (.proj 1)) (.proj 1)) v)
      rw [numNeqFormulaValue,addE,Equations.proj,Equations.proj]
      exact ih
    have h:=neqSuccCodeValid t u (.proj 0) v (numeralAtValid _ v) (numeralAtValid _ v) hprev
    unfold at2 neqPosCourse
    rw [Equations.recS]
    change VProof (eval neqPosStep v) _
    unfold neqPosStep
    have et:eval (mkSucc t) v=eval (numeralAt (add (.proj 2) (inc (.proj 1)))) v:=by
      unfold t
      rw [←numeralSuccCode]
      simp only [numeralAt,oneE,incE,addE,Equations.proj]
      change at1 numeralCanonical (S (d ⊕ₚ b))=at1 numeralCanonical (d ⊕ₚ S b)
      rw [addS]
    have eu:eval (mkSucc u) v=eval (numeralAt (inc (.proj 1))) v:=(numeralSuccCode _ v).symm
    have eq:eval (mkNeg (mkEq (mkSucc t) (mkSucc u))) v=
        eval (numNeqFormula (add (.proj (2:Fin 3)) (inc (.proj 1))) (inc (.proj 1))) v:=by
      unfold numNeqFormula
      simp only [mkNeg,mkEq,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,sndPair,eq,binModel,rawModel,et,eu]
    rw [numNeqFormulaValue,addE,incE,Equations.proj,Equations.proj] at eq
    change _=at2 (numNeqFormula (.proj 0) (.proj 1)) (d ⊕ₚ S b) (S b) at eq
    change VProof _ (at2 (numNeqFormula (.proj 0) (.proj 1)) (d ⊕ₚ S b) (S b))
    rw [←eq];exact h

/-- Exact original PA proof code for unequal model numerals. The
procedure computes the positive difference, then lifts PA1 through
successor injectivity, using symmetry for the opposite orientation. -/
def numNeqProof {k:Nat}(a b:PR k):PR k :=
  ltIf b a (two neqPosCourse b (sub a b))
    (neqSymmCode (numeralAt b) (numeralAt a) (two neqPosCourse a (sub b a)))

theorem numNeqProofValid (a b:PR k)(v:Fin k→M)(h:eval a v≠eval b v):
    VProof (eval (numNeqProof a b) v) (eval (numNeqFormula a b) v) := by
  unfold numNeqProof
  rcases leOrLt (eval a v) (eval b v) with hle|hlt
  · obtain lt|eq:=ltOrEq hle
    · rw [ltIfNo _ _ _ _ v hle]
      have hd:eval b v ⊖ₚ eval a v≠Z:=by rw [ltDiff lt];exact Equations.nz _
      have hc:=neqPosCourseValid (eval b v ⊖ₚ eval a v) (eval a v) hd
      rw [addBack _ _ hd] at hc
      have hc':VProof (eval (two neqPosCourse a (sub b a)) v) (eval (numNeqFormula b a) v):=by
        rw [twoE,subE,numNeqFormulaValue];exact hc
      exact neqSymmCodeValid _ _ _ v (numeralAtValid _ v) (numeralAtValid _ v) hc'
    · exact False.elim (h eq)
  · rw [ltIfYes _ _ _ _ v hlt,twoE,subE,numNeqFormulaValue]
    have hd:eval a v ⊖ₚ eval b v≠Z:=by rw [ltDiff hlt];exact Equations.nz _
    have hc:=neqPosCourseValid (eval a v ⊖ₚ eval b v) (eval b v) hd
    rw [addBack _ _ hd] at hc
    exact hc
#print axioms numNeqProofValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
