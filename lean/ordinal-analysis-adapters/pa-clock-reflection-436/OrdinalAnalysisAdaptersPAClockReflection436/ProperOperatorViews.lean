import OrdinalAnalysisAdaptersPAClockReflection436.ReductionDegree
import OrdinalAnalysisAdaptersPAClockReflection436.EliminationLocal
import OrdinalAnalysisAdaptersPAClockReflection436.GuardReady
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
/-- Selected Rule ABI from the normalized actual source dispatcher:
tag, principal signed formula, numerical witness, selected branch.
Tags 1,2,3,4,5,6,7 are conjunction, chosen disjunction, universal,
existential (resource/matrix premises), flip, cut, access. -/
def ruleView {k:Nat}(tag principal witness branch:PR k):PR k:=
  pair tag (pair principal (pair witness branch))
def ruleViewM (tag principal witness branch:M):M:=pairN tag (pairN principal (pairN witness branch))
def rulePrincipal :PR 1:=one first second
def ruleWitness :PR 1:=one first (one second second)
def ruleBranch :PR 1:=one second (one second second)
def rtag (r:M):M:=F r
def rprincipal (r:M):M:=F (G r)
def rwitness (r:M):M:=F (G (G r))
def rbranch (r:M):M:=G (G (G r))
theorem rulePrincipalRead (r:M):at1 rulePrincipal r=rprincipal r:=by
  unfold rulePrincipal rprincipal at1
  rw [oneE,fE];rfl
theorem ruleWitnessRead (r:M):at1 ruleWitness r=rwitness r:=by
  unfold ruleWitness rwitness at1
  rw [oneE,oneE,fE,gE];rfl
theorem ruleBranchRead (r:M):at1 ruleBranch r=rbranch r:=by
  unfold ruleBranch rbranch at1
  rw [oneE,oneE,gE,gE];rfl
theorem ruleViewFields (t p w b:M):
    rtag (ruleViewM t p w b)=t∧rprincipal (ruleViewM t p w b)=p∧
    rwitness (ruleViewM t p w b)=w∧rbranch (ruleViewM t p w b)=b := by
  simp [ruleViewM,rtag,rprincipal,rwitness,rbranch,fstPair,sndPair]
def iPrincipalTest :PR 2:=
  let B:=PR.proj (0:Fin 2)
  let r:=PR.proj (1:Fin 2)
  let t:=one first r
  eqIf (one rulePrincipal r) B
    (eqIf t (constant 1) (constant 1) (eqIf t (constant 3) (constant 1) (eqIf t (constant 5) (constant 1) .zero))) .zero
def iPrincipal (B r:M):Prop:=at2 iPrincipalTest B r=O
theorem iPrincipalExact (B r:M):iPrincipal B r↔rprincipal r=B∧(rtag r=O∨rtag r=lit 3∨rtag r=lit 5) := by
  unfold iPrincipal iPrincipalTest at2
  simp only [eqIfE',oneE,Equations.proj,fE,gE,constE,Equations.zero,rulePrincipalRead]
  change (if rprincipal r=B then if rtag r=O then (O:M) else if rtag r=lit 3 then (O:M) else if rtag r=lit 5 then (O:M) else Z else Z)=O↔_
  by_cases h:rprincipal r=B <;> by_cases j:rtag r=O <;> by_cases k:rtag r=lit 3 <;>
    by_cases n:rtag r=lit 5 <;> simp [h,j,k,n,show (Z:M)≠O from fun q=>Equations.nz _ q.symm]

def iRulePR :PR 3:=
  let i:=PR.proj (0:Fin 3)
  let B:=PR.proj (1:Fin 3)
  let r:=PR.proj (2:Fin 3)
  eqIf (two iPrincipalTest B r) (constant 1) (ruleView (constant 7) .zero i .zero) r
def iPickPR :PR 4:=
  let i:=PR.proj (0:Fin 4)
  let B:=PR.proj (1:Fin 4)
  let r:=PR.proj (2:Fin 4)
  let j:=PR.proj (3:Fin 4)
  eqIf (two iPrincipalTest B r) (constant 1) i j
theorem iRuleExact (i B r:M):at3 iRulePR i B r=
    if iPrincipal B r then ruleViewM (lit 7) Z i Z else r := by
  unfold iRulePR at3
  simp only [eqIfE',twoE,Equations.proj,ruleView,pairE,constE,Equations.zero]
  rfl

def rPrincipalTest :PR 2:=
  let A:=PR.proj (0:Fin 2)
  let r:=PR.proj (1:Fin 2)
  let t:=one first r
  eqIf (one rulePrincipal r) A
    (eqIf t (constant 2) (constant 1) (eqIf t (constant 4) (constant 1) (eqIf t (constant 5) (constant 1) .zero))) .zero
def rPrincipal (A r:M):Prop:=at2 rPrincipalTest A r=O
theorem rPrincipalExact (A r:M):rPrincipal A r↔rprincipal r=A∧(rtag r=lit 2∨rtag r=lit 4∨rtag r=lit 5) := by
  unfold rPrincipal rPrincipalTest at2
  simp only [eqIfE',oneE,Equations.proj,fE,gE,constE,Equations.zero,rulePrincipalRead]
  change (if rprincipal r=A then if rtag r=lit 2 then (O:M) else if rtag r=lit 4 then (O:M) else if rtag r=lit 5 then (O:M) else Z else Z)=O↔_
  by_cases h:rprincipal r=A <;> by_cases j:rtag r=lit 2 <;> by_cases k:rtag r=lit 4 <;>
    by_cases n:rtag r=lit 5 <;> simp [h,j,k,n,show (Z:M)≠O from fun q=>Equations.nz _ q.symm]

/-- For a single disjunct, recover the inversion index by matching
the actual selected formula against the left branch. When both
branches coincide the first index suffices. No source proof search. -/
def rInversionIndexPR :PR 2 :=
  let A:=PR.proj (0:Fin 2)
  let r:=PR.proj (1:Fin 2)
  eqIf (one first r) (constant 2)
    (eqIf (one ruleBranch r) (one first (one second (two principalPR A .zero))) .zero (constant 1))
    (eqIf (one first r) (constant 4) (one ruleWitness r) .zero)
theorem rInversionIndexExact (A r:M):at2 rInversionIndexPR A r=
    if rtag r=lit 2 then if rbranch r=viewLeft A Z then Z else O
    else if rtag r=lit 4 then rwitness r else Z := by
  unfold rInversionIndexPR at2
  simp only [eqIfE',twoE,oneE,Equations.proj,fE,gE,constE,Equations.zero,ruleWitnessRead,ruleBranchRead]
  have h0:push A (push r Fin.elim0) 0=A:=rfl
  have h1:push A (push r Fin.elim0) 1=r:=rfl
  rw [h0,h1]
  rfl

def rLowerFormulaPR :PR 2 :=
  let A:=PR.proj (0:Fin 2)
  let r:=PR.proj (1:Fin 2)
  eqIf (one first r) (constant 4)
    (one flipPR (one first (one second (two principalPR A (one ruleWitness r)))))
    (one ruleBranch r)
theorem rLowerFormulaExact (A r:M):at2 rLowerFormulaPR A r=
    if rtag r=lit 4 then flipM (viewLeft A (rwitness r)) else rbranch r := by
  unfold rLowerFormulaPR at2
  simp only [eqIfE',oneE,twoE,Equations.proj,fE,gE,constE,ruleWitnessRead,ruleBranchRead]
  have h0:push A (push r Fin.elim0) 0=A:=rfl
  have h1:push A (push r Fin.elim0) 1=r:=rfl
  rw [h0,h1]
  rfl
def rRulePR :PR 3 :=
  let A:=PR.proj (0:Fin 3)
  let r:=PR.proj (1:Fin 3)
  let j:=PR.proj (2:Fin 3)
  let B:=two rLowerFormulaPR A r
  eqIf (two rPrincipalTest A r) (constant 1)
    (ruleView (constant 6) B .zero (chooseZero j (one flipPR B) B)) r
theorem rRuleExact (A r j:M):at3 rRulePR A r j=
    if rPrincipal A r then
      ruleViewM (lit 6) (at2 rLowerFormulaPR A r) Z
        (if j=Z then flipM (at2 rLowerFormulaPR A r) else at2 rLowerFormulaPR A r)
    else r := by
  unfold rRulePR at3
  simp only [eqIfE',twoE,oneE,Equations.proj,ruleView,pairE,constE,Equations.zero,chooseE]
  change (if rPrincipal A r then ruleViewM (lit 6) (at2 rLowerFormulaPR A r) Z
    (cond j (flipM (at2 rLowerFormulaPR A r)) (at2 rLowerFormulaPR A r)) else r)=_
  by_cases h:rPrincipal A r
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases z:j=Z
    · rw [z,condZ,ite_eq_left rfl]
    · rw [condNZ z,ite_eq_right z]
  · rw [ite_eq_right h,ite_eq_right h]

def eCutTest :PR 1 :=
  eqIf first (constant 6) (chooseZero (one cutRankPR rulePrincipal) .zero (constant 1)) .zero
def eHighCut (r:M):Prop:=at1 eCutTest r=O
theorem eCutTestExact (r:M):eHighCut r↔rtag r=lit 6∧cutRank (rprincipal r)≠Z := by
  unfold eHighCut eCutTest at1
  simp only [eqIfE',chooseE,oneE,constE,Equations.zero,rulePrincipalRead]
  have e1:eval first (push r Fin.elim0)=rtag r:=rfl
  have e2:eval rulePrincipal (push r Fin.elim0)=rprincipal r:=rulePrincipalRead r
  rw [e1,e2]
  change (if rtag r=lit 6 then cond (cutRank (rprincipal r)) (Z:M) O else Z)=O↔_
  by_cases h:rtag r=lit 6
  · rw [ite_eq_left h]
    by_cases z:cutRank (rprincipal r)=Z
    · rw [z,condZ];simp [h,show (Z:M)≠O from fun q=>Equations.nz _ q.symm]
    · rw [condNZ z];simp [h,z]
  · rw [ite_eq_right h];simp [h,show (Z:M)≠O from fun q=>Equations.nz _ q.symm]
def eRulePR :PR 1:=eqIf (one eCutTest (.proj 0)) (constant 1) (ruleView (constant 7) .zero .zero .zero) (.proj 0)
theorem eRuleExact (r:M):at1 eRulePR r=if eHighCut r then ruleViewM (lit 7) Z Z Z else r := by
  unfold eRulePR at1
  simp only [eqIfE',oneE,Equations.proj,ruleView,pairE,constE,Equations.zero]
  rfl
#print axioms iPrincipalExact
#print axioms iRuleExact
#print axioms rPrincipalExact
#print axioms rRuleExact
#print axioms eCutTestExact
#print axioms eRuleExact
end PALogic.Spec.PA.Signed.Preproof
