import OrdinalAnalysisAdaptersPAModel436.NumeralEqualityLogic
import PALogic.NumericCheck.PATermPR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem numeralZeroCode (v:Fin k→M) :eval (numeralAt (.zero:PR k)) v=eval (mkZero:PR k) v := by
  apply canonicalTermEq (numeralAtValid _ v) (validZero v)
  rw [numeralAtRaw,Equations.zero,numeralRawZero,rawZero]

theorem numeralSuccCode (n:PR k)(v:Fin k→M):
    eval (numeralAt (inc n)) v=eval (mkSucc (numeralAt n)) v:=by
  apply canonicalTermEq (numeralAtValid _ v) (validSucc _ v (numeralAtValid _ v))
  rw [numeralAtRaw,incE,numeralRawSucc,rawSucc,numeralAtRaw]

def numAddBase : PR 1 := pa3Proof (numeralAt (.proj 0))
def numAddStep : PR 3 :=
  let h:PR 3:=.proj 0
  let b:PR 3:=.proj 1
  let a:PR 3:=.proj 2
  let t:=numeralAt a
  let u:=numeralAt b
  let z:=numeralAt (add a b)
  eqTransCode (mkAdd t (mkSucc u)) (mkSucc (mkAdd t u)) (mkSucc z)
    (pa4Proof t u) (succCongrCode (mkAdd t u) z h)
def numAddCourse : PR 2 := .recN numAddBase numAddStep
def numAddProof {k:Nat}(a b:PR k):PR k := two numAddCourse b a

def numAddFormula {k:Nat}(a b:PR k):PR k :=
  mkEq (mkAdd (numeralAt a) (numeralAt b)) (numeralAt (add a b))

theorem numAddFormulaValue (a b:PR k)(v:Fin k→M):
    eval (numAddFormula a b) v=at2 (numAddFormula (.proj 0) (.proj 1)) (eval a v) (eval b v) := by
  unfold numAddFormula at2
  simp only [mkEq,mkAdd,canonFE,eq,binModel,rawModel,canonTE,addE,numeralAt,oneE,Equations.proj]
  rfl

theorem numAddCourseValid (a b:M) :
    VProof (at2 numAddCourse b a) (at2 (numAddFormula (.proj 0) (.proj 1)) a b) := by
  apply Aperture.PRA.Model.induction (fun b=>VProof (at2 numAddCourse b a) (at2 (numAddFormula (.proj 0) (.proj 1)) a b))
    (by unfold VProof;pra_matrix)
  · unfold numAddCourse at2
    rw [Equations.recZ]
    let v:=push a Fin.elim0
    have h:=pa3ProofValid (numeralAt (.proj 0)) v (numeralAtValid _ v)
    change VProof (eval numAddBase v) _
    unfold numAddBase
    have e0:=numeralZeroCode (M:=M) v
    have ea:eval (numeralAt (add (.proj (0:Fin 1)) .zero)) v=eval (numeralAt (.proj 0)) v:=by
      rw [numeralAt,oneE,addE,Equations.proj,Equations.zero]
      change at1 numeralCanonical (a ⊕ₚ Z)=_
      rw [addComm,addZero]
      rw [numeralAt,oneE,Equations.proj]
      rfl
    have eq:eval (mkEq (mkAdd (numeralAt (.proj 0)) mkZero) (numeralAt (.proj 0))) v=
        eval (numAddFormula (.proj 0) .zero) v := by
      unfold numAddFormula
      simp only [mkEq,mkAdd,canonFE,eq,binModel,rawModel,canonTE,←e0,ea]
    rw [numAddFormulaValue,Equations.proj,Equations.zero] at eq
    change _=at2 (numAddFormula (.proj 0) (.proj 1)) a Z at eq
    change VProof _ (at2 (numAddFormula (.proj 0) (.proj 1)) a Z)
    rw [←eq];exact h
  · intro b ih
    let v:=push (at2 numAddCourse b a) (push b (push a Fin.elim0))
    let t:=numeralAt (.proj (2:Fin 3))
    let u:=numeralAt (.proj (1:Fin 3))
    let z:=numeralAt (add (.proj (2:Fin 3)) (.proj 1))
    have ht:=numeralAtValid (.proj (2:Fin 3)) v
    have hu:=numeralAtValid (.proj (1:Fin 3)) v
    have hz:=numeralAtValid (add (.proj (2:Fin 3)) (.proj 1)) v
    have hh:VProof (eval (.proj (0:Fin 3)) v) (eval (mkEq (mkAdd t u) z) v):=by
      rw [Equations.proj]
      change VProof (at2 numAddCourse b a) (eval (numAddFormula (.proj (2:Fin 3)) (.proj 1)) v)
      rw [numAddFormulaValue,Equations.proj,Equations.proj]
      exact ih
    have h:=eqTransCodeValid (mkAdd t (mkSucc u)) (mkSucc (mkAdd t u)) (mkSucc z) _ _ v
      (validAdd _ _ v ht (validSucc _ v hu)) (validSucc _ v (validAdd _ _ v ht hu)) (validSucc _ v hz)
      (pa4ProofValid _ _ v ht hu) (succCongrCodeValid _ _ _ v (validAdd _ _ v ht hu) hz hh)
    unfold at2 numAddCourse
    rw [Equations.recS]
    change VProof (eval numAddStep v) _
    unfold numAddStep
    have eu:eval (mkSucc u) v=eval (numeralAt (inc (.proj 1))) v:=(numeralSuccCode (.proj 1) v).symm
    have ez:eval (mkSucc z) v=eval (numeralAt (add (.proj 2) (inc (.proj 1)))) v:=by
      unfold z
      rw [←numeralSuccCode]
      simp only [numeralAt,oneE,incE,addE,Equations.proj]
      change at1 numeralCanonical (S (a ⊕ₚ b))=at1 numeralCanonical (a ⊕ₚ S b)
      rw [addS]
    have hform:eval (mkEq (mkAdd t (mkSucc u)) (mkSucc z)) v=
      eval (numAddFormula (.proj (2:Fin 3)) (inc (.proj 1))) v := by
      unfold numAddFormula
      simp only [mkEq,mkAdd,canonFE,eq,binModel,rawModel,canonTE,eu,ez,t]
    rw [numAddFormulaValue,Equations.proj,incE,Equations.proj] at hform
    change _=at2 (numAddFormula (.proj 0) (.proj 1)) a (S b) at hform
    change VProof _ (at2 (numAddFormula (.proj 0) (.proj 1)) a (S b))
    rw [←hform];exact h

theorem numAddProofValid (a b:PR k)(v:Fin k→M):
    VProof (eval (numAddProof a b) v) (eval (numAddFormula a b) v) := by
  rw [numAddProof,twoE,numAddFormulaValue]
  exact numAddCourseValid _ _


theorem modelMulLeftZero (b:M) : at2 mulPR Z b=Z := by unfold at2 mulPR;rw [Equations.recZ,Equations.zero]
theorem modelMulLeftSucc (a b:M) : at2 mulPR (S a) b=at2 mulPR a b ⊕ₚ b := by
  unfold at2 mulPR
  rw [Equations.recS,addE,Equations.proj,Equations.proj]
  rfl
theorem modelMulRightZero (a:M) : at2 mulPR a Z=Z := by
  apply Aperture.PRA.Model.induction (fun a=>at2 mulPR a Z=Z) (by pra_matrix)
  · exact modelMulLeftZero _
  · intro i ih;rw [modelMulLeftSucc,ih,addZero]
theorem modelMulRightSucc (a b:M) : at2 mulPR a (S b)=at2 mulPR a b ⊕ₚ a := by
  apply Aperture.PRA.Model.induction (fun a=>at2 mulPR a (S b)=at2 mulPR a b ⊕ₚ a) (by pra_matrix)
  · rw [modelMulLeftZero,modelMulLeftZero,addZero]
  · intro i ih
    rw [modelMulLeftSucc,modelMulLeftSucc,ih,addS,addS]
    congr 1
    rw [addAssoc,addAssoc,addComm i b]

def numMulBase : PR 1 := pa5Proof (numeralAt (.proj 0))
def numMulStep : PR 3 :=
  let h:PR 3:=.proj 0
  let b:PR 3:=.proj 1
  let a:PR 3:=.proj 2
  let t:=numeralAt a
  let u:=numeralAt b
  let p:=two mulPR a b
  let z:=numeralAt p
  let w:=numeralAt (add p a)
  let s:=mkAdd (mkMul t u) t
  let q:=mkAdd z t
  eqTransCode (mkMul t (mkSucc u)) q w
    (eqTransCode (mkMul t (mkSucc u)) s q (pa6Proof t u) (addLeftCongrCode (mkMul t u) z t h))
    (numAddProof p a)

def numMulCourse : PR 2 := .recN numMulBase numMulStep
def numMulProof {k:Nat}(a b:PR k):PR k := two numMulCourse b a
def numMulFormula {k:Nat}(a b:PR k):PR k :=
  mkEq (mkMul (numeralAt a) (numeralAt b)) (numeralAt (two mulPR a b))

theorem numMulFormulaValue (a b:PR k)(v:Fin k→M):
    eval (numMulFormula a b) v=at2 (numMulFormula (.proj 0) (.proj 1)) (eval a v) (eval b v) := by
  unfold numMulFormula at2
  simp only [mkEq,mkMul,canonFE,eq,binModel,rawModel,canonTE,twoE,numeralAt,oneE,Equations.proj]
  rfl

theorem numMulCourseValid (a b:M) :
    VProof (at2 numMulCourse b a) (at2 (numMulFormula (.proj 0) (.proj 1)) a b) := by
  apply Aperture.PRA.Model.induction (fun b=>VProof (at2 numMulCourse b a) (at2 (numMulFormula (.proj 0) (.proj 1)) a b))
    (by unfold VProof;pra_matrix)
  · unfold numMulCourse at2
    rw [Equations.recZ]
    let v:=push a Fin.elim0
    have h:=pa5ProofValid (numeralAt (.proj 0)) v (numeralAtValid _ v)
    change VProof (eval numMulBase v) _
    unfold numMulBase
    have e0:=numeralZeroCode (M:=M) v
    have ea:eval (numeralAt (two mulPR (.proj (0:Fin 1)) .zero)) v=eval (mkZero:PR 1) v:=by
      rw [numeralAt,oneE,twoE,Equations.proj,Equations.zero]
      change at1 numeralCanonical (at2 mulPR a Z)=_
      rw [modelMulRightZero,←e0,numeralAt,oneE,Equations.zero]
    have eq:eval (mkEq (mkMul (numeralAt (.proj 0)) mkZero) mkZero) v=
        eval (numMulFormula (.proj 0) .zero) v := by
      unfold numMulFormula
      simp only [mkEq,mkMul,canonFE,eq,binModel,rawModel,canonTE,←e0]
      rw [ea,e0]
    rw [numMulFormulaValue,Equations.proj,Equations.zero] at eq
    change _=at2 (numMulFormula (.proj 0) (.proj 1)) a Z at eq
    change VProof _ (at2 (numMulFormula (.proj 0) (.proj 1)) a Z)
    rw [←eq];exact h
  · intro b ih
    let v:=push (at2 numMulCourse b a) (push b (push a Fin.elim0))
    let t:=numeralAt (.proj (2:Fin 3))
    let u:=numeralAt (.proj (1:Fin 3))
    let p:=two mulPR (.proj (2:Fin 3)) (.proj 1)
    let z:=numeralAt p
    let w:=numeralAt (add p (.proj 2))
    let s:=mkAdd (mkMul t u) t
    let q:=mkAdd z t
    have ht:=numeralAtValid (.proj (2:Fin 3)) v
    have hu:=numeralAtValid (.proj (1:Fin 3)) v
    have hz:=numeralAtValid p v
    have hw:=numeralAtValid (add p (.proj 2)) v
    have hh:VProof (eval (.proj (0:Fin 3)) v) (eval (mkEq (mkMul t u) z) v):=by
      rw [Equations.proj]
      change VProof (at2 numMulCourse b a) (eval (numMulFormula (.proj (2:Fin 3)) (.proj 1)) v)
      rw [numMulFormulaValue,Equations.proj,Equations.proj];exact ih
    have hs:=validAdd (mkMul t u) t v (validMul _ _ v ht hu) ht
    have hq:=validAdd z t v hz ht
    have hl:=validMul t (mkSucc u) v ht (validSucc _ v hu)
    have h1:=eqTransCodeValid (mkMul t (mkSucc u)) s q _ _ v hl hs hq
      (pa6ProofValid _ _ v ht hu) (addLeftCongrCodeValid _ _ _ _ v (validMul _ _ v ht hu) hz ht hh)
    have h2:=numAddProofValid p (.proj 2) v
    have h:=eqTransCodeValid (mkMul t (mkSucc u)) q w _ _ v hl hq hw h1 h2
    unfold at2 numMulCourse
    rw [Equations.recS]
    change VProof (eval numMulStep v) _
    unfold numMulStep
    have eu:eval (mkSucc u) v=eval (numeralAt (inc (.proj 1))) v:=(numeralSuccCode (.proj 1) v).symm
    have ew:eval w v=eval (numeralAt (two mulPR (.proj 2) (inc (.proj 1)))) v:=by
      unfold w p
      simp only [numeralAt,oneE,addE,twoE,incE,Equations.proj]
      change at1 numeralCanonical (at2 mulPR a b ⊕ₚ a)=at1 numeralCanonical (at2 mulPR a (S b))
      rw [modelMulRightSucc]
    have hform:eval (mkEq (mkMul t (mkSucc u)) w) v=
      eval (numMulFormula (.proj (2:Fin 3)) (inc (.proj 1))) v := by
      unfold numMulFormula
      simp only [mkEq,mkMul,canonFE,eq,binModel,rawModel,canonTE,eu,ew,t]
    rw [numMulFormulaValue,Equations.proj,incE,Equations.proj] at hform
    change _=at2 (numMulFormula (.proj 0) (.proj 1)) a (S b) at hform
    change VProof _ (at2 (numMulFormula (.proj 0) (.proj 1)) a (S b))
    rw [←hform];exact h

theorem numMulProofValid (a b:PR k)(v:Fin k→M):
    VProof (eval (numMulProof a b) v) (eval (numMulFormula a b) v) := by
  rw [numMulProof,twoE,numMulFormulaValue]
  exact numMulCourseValid _ _
#print axioms numMulProofValid
#print axioms numAddCourseValid
#print axioms numAddProofValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
