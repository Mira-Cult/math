import OrdinalAnalysisAdaptersPAModel436.NumeralDisequalityProof
import OrdinalAnalysisAdaptersPAModel436.BooleanProofLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

def ltStepFromOr (t u c:PR k):PR k :=
  let p:=mkLt t (mkSucc u)
  let o:=mkOr (mkLt t u) (mkEq t u)
  let a:=mkImp p o
  let b:=mkImp o p
  mpProof o p (mpProof (mkAnd a b) b (andRightProof a b) (ltSuccProof t u)) c

theorem ltStepFromOrValid (t u c:PR k)(v:Fin k→M)(ht:VTerm (eval t v))(hu:VTerm (eval u v))
    (hc:VProof (eval c v) (eval (mkOr (mkLt t u) (mkEq t u)) v)):
    VProof (eval (ltStepFromOr t u c) v) (eval (mkLt t (mkSucc u)) v) := by
  let p:=mkLt t (mkSucc u)
  let o:=mkOr (mkLt t u) (mkEq t u)
  let a:=mkImp p o
  let b:=mkImp o p
  have hp:=validLt t (mkSucc u) v ht (validSucc _ v hu)
  have ho:=orCodeValid _ _ v (validLt _ _ v ht hu) (validEq _ _ v ht hu)
  have ha:=validImp _ _ v hp ho
  have hb:=validImp _ _ v ho hp
  exact mpProofValid _ _ _ _ v (mpProofValid _ _ _ _ v (andRightValid a b v ha hb) (ltSuccProofValid _ _ v ht hu) hb) hc hp

def ltBaseCode (t:PR k):PR k :=
  ltStepFromOr t t (mpProof (mkEq t t) (mkOr (mkLt t t) (mkEq t t))
    (orRightProof (mkLt t t) (mkEq t t)) (eqReflProof t))
theorem ltBaseCodeValid (t:PR k)(v:Fin k→M)(ht:VTerm (eval t v)):
    VProof (eval (ltBaseCode t) v) (eval (mkLt t (mkSucc t)) v) :=
  ltStepFromOrValid _ _ _ v ht ht
    (mpProofValid _ _ _ _ v (orRightValid _ _ v (validLt _ _ v ht ht) (validEq _ _ v ht ht))
      (eqReflProofValid _ v ht) (orCodeValid _ _ v (validLt _ _ v ht ht) (validEq _ _ v ht ht)))

def ltAdvanceCode (t u c:PR k):PR k :=
  ltStepFromOr t u (mpProof (mkLt t u) (mkOr (mkLt t u) (mkEq t u)) (orLeftProof (mkLt t u) (mkEq t u)) c)
theorem ltAdvanceCodeValid (t u c:PR k)(v:Fin k→M)(ht:VTerm (eval t v))(hu:VTerm (eval u v))
    (hc:VProof (eval c v) (eval (mkLt t u) v)):
    VProof (eval (ltAdvanceCode t u c) v) (eval (mkLt t (mkSucc u)) v) :=
  ltStepFromOrValid _ _ _ v ht hu
    (mpProofValid _ _ _ _ v (orLeftValid _ _ v (validLt _ _ v ht hu) (validEq _ _ v ht hu))
      hc (orCodeValid _ _ v (validLt _ _ v ht hu) (validEq _ _ v ht hu)))

def numLtFormula {k:Nat}(a b:PR k):PR k := mkLt (numeralAt a) (numeralAt b)
theorem numLtFormulaValue (a b:PR k)(v:Fin k→M):
    eval (numLtFormula a b) v=at2 (numLtFormula (.proj 0) (.proj 1)) (eval a v) (eval b v) := by
  unfold numLtFormula at2
  simp only [mkLt,canonFE,lt,binModel,rawModel,numeralAt,oneE,Equations.proj]
  rfl

def ltGapBase : PR 1 := ltBaseCode (numeralAt (.proj 0))
def ltGapStep : PR 3 :=
  ltAdvanceCode (numeralAt (.proj 2)) (numeralAt (inc (add (.proj 2) (.proj 1)))) (.proj 0)
def ltGapCourse : PR 2 := .recN ltGapBase ltGapStep
theorem ltGapCourseValid (a d:M):
    VProof (at2 ltGapCourse d a) (at2 (numLtFormula (.proj 0) (.proj 1)) a (S (a ⊕ₚ d))) := by
  apply Aperture.PRA.Model.induction (fun d=>VProof (at2 ltGapCourse d a) (at2 (numLtFormula (.proj 0) (.proj 1)) a (S (a ⊕ₚ d))))
    (by unfold VProof plusM;pra_matrix)
  · unfold ltGapCourse at2
    rw [Equations.recZ]
    let v:=push a Fin.elim0
    let t:=numeralAt (.proj (0:Fin 1))
    have h:=ltBaseCodeValid t v (numeralAtValid _ v)
    have eq:eval (mkLt t (mkSucc t)) v=eval (numLtFormula (.proj 0) (inc (.proj 0))) v:=by
      unfold t numLtFormula
      simp only [mkLt,canonFE,lt,binModel,rawModel,numeralSuccCode]
    rw [numLtFormulaValue,incE,Equations.proj] at eq
    change _=at2 (numLtFormula (.proj 0) (.proj 1)) a (S a) at eq
    change VProof _ (at2 (numLtFormula (.proj 0) (.proj 1)) a (S (a ⊕ₚ Z)))
    rw [addComm a Z,addZero,←eq];exact h
  · intro d ih
    let v:=push (at2 ltGapCourse d a) (push d (push a Fin.elim0))
    let t:=numeralAt (.proj (2:Fin 3))
    let u:=numeralAt (inc (add (.proj (2:Fin 3)) (.proj 1)))
    have hc:VProof (eval (.proj (0:Fin 3)) v) (eval (mkLt t u) v):=by
      rw [Equations.proj]
      change VProof (at2 ltGapCourse d a) (eval (numLtFormula (.proj 2) (inc (add (.proj 2) (.proj 1)))) v)
      rw [numLtFormulaValue,incE,addE,Equations.proj,Equations.proj]
      exact ih
    have h:=ltAdvanceCodeValid t u (.proj 0) v (numeralAtValid _ v) (numeralAtValid _ v) hc
    unfold at2 ltGapCourse
    rw [Equations.recS]
    change VProof (eval ltGapStep v) _
    unfold ltGapStep
    have eu:eval (mkSucc u) v=eval (numeralAt (inc (add (.proj 2) (inc (.proj 1))))) v:=by
      unfold u
      rw [←numeralSuccCode]
      simp only [numeralAt,oneE,incE,addE,Equations.proj]
      change at1 numeralCanonical (S (S (a ⊕ₚ d)))=at1 numeralCanonical (S (a ⊕ₚ S d))
      rw [addS]
    have eq:eval (mkLt t (mkSucc u)) v=eval (numLtFormula (.proj 2) (inc (add (.proj 2) (inc (.proj 1))))) v:=by
      unfold numLtFormula
      simp only [mkLt,canonFE,lt,binModel,rawModel,t,eu]
    rw [numLtFormulaValue,incE,addE,incE,Equations.proj,Equations.proj] at eq
    change _=at2 (numLtFormula (.proj 0) (.proj 1)) a (S (a ⊕ₚ S d)) at eq
    change VProof _ (at2 (numLtFormula (.proj 0) (.proj 1)) a (S (a ⊕ₚ S d)))
    rw [←eq];exact h

def numLtProof {k:Nat}(a b:PR k):PR k := two ltGapCourse (sub b (inc a)) a
theorem numLtProofValid (a b:PR k)(v:Fin k→M)(h:eval a v<ₚ eval b v):
    VProof (eval (numLtProof a b) v) (eval (numLtFormula a b) v) := by
  rw [numLtProof,twoE,subE,incE,numLtFormulaValue]
  have hr:=ltGapCourseValid (eval a v) (eval b v ⊖ₚ S (eval a v))
  have dd:eval b v ⊖ₚ eval a v≠Z:=by rw [ltDiff h];exact Equations.nz _
  have hh:=addBack _ _ dd
  rw [ltDiff h,addSucc,addComm] at hh
  rw [hh] at hr;exact hr

def notOrCode (p q a b:PR k):PR k :=
  let o:=mkOr p q
  let h:=mpProof (mkNeg p) (mkImp o q)
    (exchangeProof o (mkNeg p) q (identityCode o)) a
  mpProof (mkNeg q) (mkNeg o) (negCongrProof o q h) b

theorem notOrCodeValid (p q a b:PR k)(v:Fin k→M)
    (hp:VForm (eval p v))(hq:VForm (eval q v))
    (ha:VProof (eval a v) (eval (mkNeg p) v))(hb:VProof (eval b v) (eval (mkNeg q) v)):
    VProof (eval (notOrCode p q a b) v) (eval (mkNeg (mkOr p q)) v) := by
  let o:=mkOr p q
  have ho:=orCodeValid p q v hp hq
  have hnp:=validNeg p v hp
  have h:=mpProofValid _ _ _ _ v (exchangeValid o (mkNeg p) q (identityCode o) v ho hnp hq (identityCodeValid o v ho))
    ha (validImp _ _ v ho hq)
  exact mpProofValid _ _ _ _ v (negCongrValid _ _ _ v ho hq h) hb (validNeg _ v ho)

def notLtAdvanceCode (t u a b:PR k):PR k :=
  let p:=mkLt t (mkSucc u)
  let o:=mkOr (mkLt t u) (mkEq t u)
  let l:=mkImp p o
  let r:=mkImp o p
  let h:=mpProof (mkAnd l r) l (andLeftProof l r) (ltSuccProof t u)
  mpProof (mkNeg o) (mkNeg p) (negCongrProof p o h) (notOrCode (mkLt t u) (mkEq t u) a b)

theorem notLtAdvanceCodeValid (t u a b:PR k)(v:Fin k→M)
    (ht:VTerm (eval t v))(hu:VTerm (eval u v))
    (ha:VProof (eval a v) (eval (mkNeg (mkLt t u)) v))
    (hb:VProof (eval b v) (eval (mkNeg (mkEq t u)) v)):
    VProof (eval (notLtAdvanceCode t u a b) v) (eval (mkNeg (mkLt t (mkSucc u))) v) := by
  let p:=mkLt t (mkSucc u)
  let o:=mkOr (mkLt t u) (mkEq t u)
  let l:=mkImp p o
  let r:=mkImp o p
  have hp:=validLt t (mkSucc u) v ht (validSucc _ v hu)
  have hlt:=validLt t u v ht hu
  have heq:=validEq t u v ht hu
  have ho:=orCodeValid _ _ v hlt heq
  have hl:=validImp _ _ v hp ho
  have hr:=validImp _ _ v ho hp
  have h:=mpProofValid _ _ _ _ v (andLeftValid l r v hl hr) (ltSuccProofValid _ _ v ht hu) hl
  exact mpProofValid _ _ _ _ v (negCongrValid _ _ _ v hp ho h) (notOrCodeValid _ _ _ _ v hlt heq ha hb) (validNeg _ v hp)

def numNotLtFormula {k:Nat}(a b:PR k):PR k := mkNeg (numLtFormula a b)
theorem numNotLtFormulaValue (a b:PR k)(v:Fin k→M):
    eval (numNotLtFormula a b) v=at2 (numNotLtFormula (.proj 0) (.proj 1)) (eval a v) (eval b v) := by
  unfold numNotLtFormula
  rw [mkNeg,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,rawModel,numLtFormulaValue]
  unfold at2
  simp only [mkNeg,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,rawModel,numLtFormulaValue,Equations.proj]

def notLtBase : PR 1 := ltZeroProof (numeralAt (.proj 0))
def notLtStep : PR 3 := notLtAdvanceCode (numeralAt (.proj 2)) (numeralAt (.proj 1)) (.proj 0) (numNeqProof (.proj 2) (.proj 1))
def notLtCourse : PR 2 := .recN notLtBase notLtStep

theorem notLtCourseValid (a b:M)(hle:b≤ₚ a):
    VProof (at2 notLtCourse b a) (at2 (numNotLtFormula (.proj 0) (.proj 1)) a b) := by
  have all : ∀ j:M,j≤ₚ a→VProof (at2 notLtCourse j a) (at2 (numNotLtFormula (.proj 0) (.proj 1)) a j) := by
    apply Aperture.PRA.Model.induction
      (fun j=>j≤ₚ a→VProof (at2 notLtCourse j a) (at2 (numNotLtFormula (.proj 0) (.proj 1)) a j))
      (by unfold LEq VProof;pra_matrix)
    · intro _
      unfold at2 notLtCourse
      rw [Equations.recZ]
      let v:=push a Fin.elim0
      have h:=ltZeroProofValid (numeralAt (.proj 0)) v (numeralAtValid _ v)
      have e0:=numeralZeroCode (M:=M) v
      have eq:eval (mkNeg (mkLt (numeralAt (.proj 0)) mkZero)) v=eval (numNotLtFormula (.proj 0) .zero) v:=by
        unfold numNotLtFormula numLtFormula
        simp only [mkNeg,mkLt,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,sndPair,lt,binModel,rawModel,e0]
      rw [numNotLtFormulaValue,Equations.proj,Equations.zero] at eq
      change _=at2 (numNotLtFormula (.proj 0) (.proj 1)) a Z at eq
      change VProof _ (at2 (numNotLtFormula (.proj 0) (.proj 1)) a Z)
      rw [←eq];exact h
    · intro j ih hj
      let v:=push (at2 notLtCourse j a) (push j (push a Fin.elim0))
      let t:=numeralAt (.proj (2:Fin 3))
      let u:=numeralAt (.proj (1:Fin 3))
      have hp:VProof (eval (.proj (0:Fin 3)) v) (eval (mkNeg (mkLt t u)) v):=by
        rw [Equations.proj]
        change VProof (at2 notLtCourse j a) (eval (numNotLtFormula (.proj 2) (.proj 1)) v)
        rw [numNotLtFormulaValue,Equations.proj,Equations.proj]
        exact ih (leTrans (leStep _) hj)
      have hne:eval (.proj (2:Fin 3)) v≠eval (.proj 1) v:=by
        rw [Equations.proj,Equations.proj]
        change a≠j
        exact (ltNe hj).symm
      have h:=notLtAdvanceCodeValid t u (.proj 0) (numNeqProof (.proj 2) (.proj 1)) v
        (numeralAtValid _ v) (numeralAtValid _ v) hp (numNeqProofValid _ _ v hne)
      unfold at2 notLtCourse
      rw [Equations.recS]
      change VProof (eval notLtStep v) _
      unfold notLtStep
      have eu:eval (mkSucc u) v=eval (numeralAt (inc (.proj 1))) v:=(numeralSuccCode _ v).symm
      have eq:eval (mkNeg (mkLt t (mkSucc u))) v=eval (numNotLtFormula (.proj 2) (inc (.proj 1))) v:=by
        unfold numNotLtFormula numLtFormula
        simp only [mkNeg,mkLt,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,sndPair,lt,binModel,rawModel,eu,t]
      rw [numNotLtFormulaValue,incE,Equations.proj,Equations.proj] at eq
      change _=at2 (numNotLtFormula (.proj 0) (.proj 1)) a (S j) at eq
      change VProof _ (at2 (numNotLtFormula (.proj 0) (.proj 1)) a (S j))
      rw [←eq];exact h
  exact all b hle

def numNotLtProof {k:Nat}(a b:PR k):PR k := two notLtCourse b a
theorem numNotLtProofValid (a b:PR k)(v:Fin k→M)(h:eval b v≤ₚ eval a v):
    VProof (eval (numNotLtProof a b) v) (eval (numNotLtFormula a b) v) := by
  rw [numNotLtProof,twoE,numNotLtFormulaValue]
  exact notLtCourseValid _ _ h
#print axioms numNotLtProofValid
#print axioms numLtProofValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
