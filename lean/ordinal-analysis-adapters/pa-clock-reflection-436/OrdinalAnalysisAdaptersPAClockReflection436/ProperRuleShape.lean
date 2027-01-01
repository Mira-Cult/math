import OrdinalAnalysisAdaptersPAClockReflection436.ProperPrincipalCases
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofLeaf
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def eqBit {k:Nat}(a b:PR k):PR k:=eqIf a b (constant 1) .zero
def andBit {k:Nat}(a b:PR k):PR k:=eqIf a (constant 1) b .zero
def orBit {k:Nat}(a b:PR k):PR k:=eqIf a (constant 1) (constant 1) b
def leBit {k:Nat}(a b:PR k):PR k:=ltIf b a .zero (constant 1)
def ltBit {k:Nat}(a b:PR k):PR k:=ltIf a b (constant 1) .zero

theorem eqBitRead {k:Nat}(a b:PR k)(v:Fin k→M):eval (eqBit a b) v=O↔eval a v=eval b v := by
  unfold eqBit
  simp only [eqIfE',constE,Equations.zero,show (lit 1:M)=O from rfl]
  split <;> simp_all [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem andBitRead {k:Nat}(a b:PR k)(v:Fin k→M):eval (andBit a b) v=O↔eval a v=O∧eval b v=O := by
  unfold andBit
  simp only [eqIfE',constE,Equations.zero,show (lit 1:M)=O from rfl]
  split <;> simp_all [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem orBitRead {k:Nat}(a b:PR k)(v:Fin k→M):eval (orBit a b) v=O↔eval a v=O∨eval b v=O := by
  unfold orBit
  simp only [eqIfE',constE,show (lit 1:M)=O from rfl]
  split <;> simp_all
theorem leBitRead {k:Nat}(a b:PR k)(v:Fin k→M):eval (leBit a b) v=O↔eval a v≤ₚeval b v := by
  unfold leBit
  by_cases lt:eval b v<ₚeval a v
  · rw [ltIfYes _ _ _ _ _ lt,Equations.zero]
    exact ⟨fun e=>False.elim (Equations.nz _ e.symm),fun h=>False.elim (notLT _ (leTrans lt h))⟩
  · rw [ltIfNo _ _ _ _ _ ((leOrLt _ _).resolve_right lt),constE]
    exact iff_of_true rfl ((leOrLt _ _).resolve_right lt)
theorem ltBitRead {k:Nat}(a b:PR k)(v:Fin k→M):eval (ltBit a b) v=O↔eval a v<ₚeval b v := by
  unfold ltBit
  by_cases lt:eval a v<ₚeval b v
  · rw [ltIfYes _ _ _ _ _ lt,constE];exact iff_of_true rfl lt
  · rw [ltIfNo _ _ _ _ _ ((leOrLt _ _).resolve_right lt),Equations.zero]
    exact iff_of_false (fun e=>Equations.nz _ e.symm) lt

def viewTagPR {k:Nat}(A i:PR k):PR k:=one first (two principalPR A i)
def viewLeftPR {k:Nat}(A i:PR k):PR k:=one first (one second (two principalPR A i))
def viewRightPR {k:Nat}(A i:PR k):PR k:=one second (one second (two principalPR A i))

def signedAtomTruthPR :PR 1:=
  let a:=PR.proj (0:Fin 1)
  eqIf (two Identity.atomTruthPR (one second a) .zero) (constant 1)
    (eqBit (one first a) .zero) (eqBit (one first a) (constant 1))
theorem signedAtomTruthRead (A:M):at1 signedAtomTruthPR A=O↔
    (if Identity.atomTruth (G A) Z then F A=Z else F A=O) := by
  unfold signedAtomTruthPR at1
  simp only [eqIfE',twoE,oneE,Equations.proj,constE,Equations.zero,gE,show (lit 1:M)=O from rfl]
  change (if Identity.atomTruth (G A) Z then _ else _)=O↔_
  by_cases h:Identity.atomTruth (G A) Z
  · rw [ite_eq_left h,ite_eq_left h,eqBitRead,oneE,Equations.proj,Equations.zero,fE]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,eqBitRead,oneE,Equations.proj,constE,fE]
    rfl

def literalTruthPR :PR 1:=
  let a:=PR.proj (0:Fin 1)
  let raw:=one second a
  orBit (eqBit (one first a) (constant 2))
    (andBit (ltBit (one first a) (constant 2)) (andBit (one signedValidPR a)
      (andBit (orBit (eqBit (one first raw) .zero) (eqBit (one first raw) (constant 1)))
        (one signedAtomTruthPR a))))
def literalTruth (A:M):Prop:=at1 literalTruthPR A=O

theorem literalTruthRead (A:M):literalTruth A↔F A=lit 2∨
    (F A<ₚlit 2∧signedValid A∧(F (G A)=Z∨F (G A)=O)∧
      (if Identity.atomTruth (G A) Z then F A=Z else F A=O)) := by
  unfold literalTruth literalTruthPR at1
  simp only [orBitRead,andBitRead,eqBitRead,ltBitRead,oneE,twoE,Equations.proj,constE,Equations.zero,fE,gE,
    show (lit 1:M)=O from rfl,signedAtomTruthRead]
  rfl

def terminalPR {k:Nat}(q r:PR k):PR k:=
  let w:=one endP q
  let A:=one rulePrincipal r
  let B:=one ruleBranch r
  orBit (andBit (two memberPR' A w) (one literalTruthPR A))
    (andBit (two memberPR' B w) (one literalTruthPR B))
def terminalGood (q r:M):Prop:=
  (member (rprincipal r) (endM q)∧literalTruth (rprincipal r))∨
  (member (rbranch r) (endM q)∧literalTruth (rbranch r))

theorem terminalRead {k:Nat}(q r:PR k)(xs:Fin k→M):
    eval (terminalPR q r) xs=O↔terminalGood (eval q xs) (eval r xs) := by
  unfold terminalPR terminalGood
  simp only [orBitRead,andBitRead,oneE,twoE,rulePrincipalRead,ruleBranchRead]
  rfl

def logicalShapePR {k:Nat}(q r:PR k):PR k:=
  let A:=one rulePrincipal r
  andBit (one signedValidPR A) (andBit (two memberPR' A (one endP q))
    (eqBit (viewTagPR A .zero) (one first r)))

def ruleShapePR :PR 3:=
  let q:=PR.proj (0:Fin 3)
  let j:=PR.proj (1:Fin 3)
  let r:=PR.proj (2:Fin 3)
  let t:=one first r
  let A:=one rulePrincipal r
  let w:=one ruleWitness r
  let b:=one ruleBranch r
  eqIf t .zero (terminalPR q r)
    (eqIf t (constant 7) (constant 1)
      (eqIf t (constant 6)
        (andBit (one signedValidPR A) (andBit (leBit (one cutRankPR A) (one cutP q))
          (eqBit b (chooseZero j (one flipPR A) A))))
        (andBit (logicalShapePR q r)
          (eqIf t (constant 1) (eqBit b (two branchOfPR A j))
            (eqIf t (constant 2) (orBit (eqBit b (viewLeftPR A .zero)) (eqBit b (viewRightPR A .zero)))
              (eqIf t (constant 3) (andBit (eqBit w j) (eqBit b (viewLeftPR A j)))
                (eqIf t (constant 4) (eqBit b (chooseZero j (memberPR w) (viewLeftPR A w)))
                  (eqIf t (constant 5) (eqBit b (viewLeftPR A .zero)) .zero))))))))

def logicalShape (q r:M):Prop:=signedValid (rprincipal r)∧member (rprincipal r) (endM q)∧
    viewTag (rprincipal r) Z=rtag r

def ruleShape (q j r:M):Prop:=
  let t:=rtag r
  let A:=rprincipal r
  let w:=rwitness r
  let b:=rbranch r
  if t=Z then terminalGood q r
  else if t=lit 7 then True
  else if t=lit 6 then signedValid A∧cutRank A≤ₚcutM q∧b=cond j (flipM A) A
  else logicalShape q r∧
    (if t=O then b=branchOf A j
     else if t=lit 2 then b=viewLeft A Z∨b=viewRight A Z
     else if t=lit 3 then w=j∧b=viewLeft A j
     else if t=lit 4 then b=cond j (pairN (lit 2) w) (viewLeft A w)
     else if t=lit 5 then b=viewLeft A Z
     else False)

theorem logicalShapeRead {k:Nat}(q r:PR k)(xs:Fin k→M):
    eval (logicalShapePR q r) xs=O↔logicalShape (eval q xs) (eval r xs) := by
  unfold logicalShapePR logicalShape viewTagPR
  simp only [andBitRead,eqBitRead,oneE,twoE,rulePrincipalRead,Equations.zero,fE]
  rfl

theorem ruleShapeExact (q j r:M):at3 ruleShapePR q j r=O↔ruleShape q j r := by
  unfold ruleShapePR ruleShape at3
  dsimp only
  simp only [eqIfE',terminalRead,logicalShapeRead,andBitRead,orBitRead,eqBitRead,leBitRead,
    oneE,twoE,Equations.proj,constE,Equations.zero,fE,gE,rulePrincipalRead,ruleWitnessRead,ruleBranchRead,
    chooseE,memberPR,pairE,viewLeftPR,viewRightPR]
  have e0:push q (push j (push r Fin.elim0)) 0=q:=rfl
  have e1:push q (push j (push r Fin.elim0)) 1=j:=rfl
  have e2:push q (push j (push r Fin.elim0)) 2=r:=rfl
  simp only [e0,e1,e2]
  unfold rtag
  by_cases h0:F r=Z
  · simp only [h0,ite_true,terminalRead,Equations.proj,e0,e2]
  · simp only [h0,ite_false]
    by_cases h7:F r=lit 7
    · simp only [h7,ite_true,constE,show (lit 1:M)=O from rfl,eq_self,iff_true]
    · simp only [h7,ite_false]
      by_cases h6:F r=lit 6
      · simp only [h6,ite_true,andBitRead,leBitRead,eqBitRead,oneE,twoE,Equations.proj,e0,e1,e2,
          rulePrincipalRead,ruleBranchRead,chooseE]
        rfl
      · simp only [h6,ite_false,andBitRead,logicalShapeRead,Equations.proj,e0,e2,eqIfE',oneE,constE,fE]
        by_cases h1:F r=O
        · simp only [h1,show (lit 1:M)=O from rfl,ite_true,eqBitRead,oneE,twoE,Equations.proj,e0,e1,e2,
            rulePrincipalRead,ruleBranchRead]
          rfl
        · simp only [h1,show (lit 1:M)=O from rfl,ite_false]
          by_cases h2:F r=lit 2
          · simp only [h2,ite_true,orBitRead,eqBitRead,viewLeftPR,viewRightPR,oneE,twoE,Equations.proj,
              e0,e1,e2,rulePrincipalRead,ruleBranchRead,Equations.zero,fE,gE]
            rfl
          · simp only [h2,ite_false]
            by_cases h3:F r=lit 3
            · simp only [h3,ite_true,andBitRead,eqBitRead,viewLeftPR,oneE,twoE,Equations.proj,e0,e1,e2,
                rulePrincipalRead,ruleBranchRead,ruleWitnessRead,fE,gE]
              rfl
            · simp only [h3,ite_false]
              by_cases h4:F r=lit 4
              · simp only [h4,ite_true,eqBitRead,viewLeftPR,oneE,twoE,Equations.proj,e0,e1,e2,
                  rulePrincipalRead,ruleBranchRead,ruleWitnessRead,chooseE,memberPR,pairE,constE,fE,gE]
                rfl
              · simp only [h4,ite_false]
                by_cases h5:F r=lit 5
                · simp only [h5,ite_true,eqBitRead,viewLeftPR,oneE,twoE,Equations.proj,e0,e1,e2,
                    rulePrincipalRead,ruleBranchRead,Equations.zero,fE,gE]
                  rfl
                · simp only [h5,ite_false,Equations.zero,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
#print axioms literalTruthRead
#print axioms ruleShapeExact
end PALogic.Spec.PA.Signed.Preproof
