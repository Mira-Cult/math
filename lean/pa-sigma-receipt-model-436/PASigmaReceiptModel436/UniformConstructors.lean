import PASigmaReceiptModel436.DynamicEnvironment
import PASigmaReceiptModel436.ReceiptTemplate
import PAAnalysis.SigmaReceipt.SigmaSyntaxTop

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

theorem verifyDynamicExact (f e r:M) : at3 verifyPR f e r=O ↔ at1 formValidPR f=O ∧ ⟦mode I,r⟧=O ∧ ⟦form I,r⟧=Aperture.PRA.Packed.G f ∧ ⟦env I,r⟧=e ∧ acceptedM r := by
  classical
  unfold verifyPR at3
  simp only [eqIfE',oneE,constE,Equations.proj,Equations.zero]
  change (if at1 formValidPR f=O then if ⟦mode I,r⟧=O then if ⟦form I,r⟧=Aperture.PRA.Packed.G f then if ⟦env I,r⟧=e then at1 checkPR r else Z else Z else Z else Z)=O ↔ _
  simp only [mode,form,env,runFM,runTM,runIM]
  by_cases a:at1 formValidPR f=O <;> by_cases b:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G r)=O <;>
    by_cases c:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r))=Aperture.PRA.Packed.G f <;>
    by_cases d:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r)))=e <;>
    simp [a,b,c,d,acceptedM,show (Z:M)≠O from Ne.symm (Equations.nz Z)]

theorem syntaxDynamicExact (f e r:M) : at3 syntaxPR f e r=O ↔ at1 formValidPR f=O ∧ ⟦mode I,r⟧=Z ∧ ⟦form I,r⟧=Aperture.PRA.Packed.G f ∧ ⟦env I,r⟧=e ∧ acceptedM r := by
  classical
  unfold syntaxPR at3
  simp only [eqIfE',oneE,constE,Equations.proj,Equations.zero]
  change (if at1 formValidPR f=O then if ⟦mode I,r⟧=Z then if ⟦form I,r⟧=Aperture.PRA.Packed.G f then if ⟦env I,r⟧=e then at1 checkPR r else Z else Z else Z else Z)=O ↔ _
  simp only [mode,form,env,runFM,runTM,runIM]
  by_cases a:at1 formValidPR f=O <;> by_cases b:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G r)=Z <;>
    by_cases c:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r))=Aperture.PRA.Packed.G f <;>
    by_cases d:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r)))=e <;>
    simp [a,b,c,d,acceptedM,show (Z:M)≠O from Ne.symm (Equations.nz Z)]
#print axioms verifyDynamicExact
#print axioms syntaxDynamicExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard
open Aperture.Code Aperture.Bridge Aperture.Code.BoundedReceiptGuard
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

/-- Actual syntactic environment guard, uniformly in a model-valued name. -/
theorem envCheckDynIntro (B:Nat→M→Prop)(ind:FullInduction B)(Q:M→Prop)(owner x v e f:E)(n:M)
    (hf:⟦f,n⟧=setDyn ⟦x,n⟧ ⟦v,n⟧ ⟦e,n⟧) : holdsM Q owner n (envCheck x v e f) := by
  classical
  unfold envCheck
  rw [holdsM]
  intro i _
  change ⟦get (F I) (up f),pairN i n⟧=⟦eqIf (F I) (up x) (up v) (get (F I) (up e)),pairN i n⟧
  simp only [runGetM,runFM,runIM,fstPair,runUpM,hf,dynamicSetExact B ind]
  unfold at1
  rw [eqIfE']
  change (if i=at1 x n then at1 v n else at2 wordGetDPR i (at1 e n))=_
  simp only [show eval (F I) (push (pairN i n) Fin.elim0)=i from by change at1 (F I) (pairN i n)=i;simp [fstPair],
    show eval (up x) (push (pairN i n) Fin.elim0)=at1 x n from runUpM x i n,
    show eval (up v) (push (pairN i n) Fin.elim0)=at1 v n from runUpM v i n,
    show eval (get (F I) (up e)) (push (pairN i n) Fin.elim0)=at2 wordGetDPR i (at1 e n) from by change at1 (get (F I) (up e)) (pairN i n)=_;simp [fstPair]]

def exNodeM (x v e a:M) := nodeM (lit 6) O (pairN (lit 4) (pairN (lit 5) (pairN x (pairN (lit 4) ⟦form I,a⟧)))) e (pairN x (pairN v a))

theorem admitExDyn (B:Nat→M→Prop)(ind:FullInduction B)(x v e a:M)
    (aa:acceptedM a)(am:⟦mode I,a⟧=O)(ae:⟦env I,a⟧=setDyn x v e) : acceptedM (exNodeM x v e a) := by
  let r:=exNodeM x v e a
  have pl : pairN x (pairN v a)<ₚ r:=payloadStrictM _ _ _ _ _ (fun z=>by have z':6=0:=litInjective 6 0 z;contradiction)
  have al : a<ₚ r := leTrans (leSucc (leTrans (sndSmall v a) (sndSmall x (pairN v a)))) pl
  apply admitM r (by simp only [r,exNodeM,nodeMode];exact modeSmall O (.inr rfl))
  refine ⟨existential,by simp,?_⟩
  have af' : Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G a))=⟦form I,a⟧:=by simp [form]
  have am' : Aperture.PRA.Packed.F (Aperture.PRA.Packed.G a)=lit 1 := by change _=O;simpa only [mode,runFM,runTM,runIM] using am
  simp only [existential,both,holdsM,unlessSyntax,runCM,runIM,runFM,runTM,runPM,r,exNodeM,mode,form,env,payload,tag,nodeM,
    fstPair,sndPair,am',existsE,forallE,neg,true_and,and_true]
  refine ⟨⟨by simpa only [r,exNodeM,nodeM,form,runFM,runTM,runIM] using al,aa⟩,?_⟩
  right
  apply envCheckDynIntro B ind
  simpa [env,runFM,runTM,runIM,fstPair,sndPair] using ae

def exNodePR : PR 4 :=
  let a : PR 4 := .proj 0
  let e : PR 4 := .proj 1
  let v : PR 4 := .proj 2
  let x : PR 4 := .proj 3
  Aperture.Code.pair (constant 6) (Aperture.Code.pair (constant 1)
    (Aperture.Code.pair (Aperture.Code.pair (constant 4) (Aperture.Code.pair (constant 5) (Aperture.Code.pair x (Aperture.Code.pair (constant 4) (one (form I) a)))))
      (Aperture.Code.pair e (Aperture.Code.pair x (Aperture.Code.pair v a)))))

def exConstructorRel : Relation 0 := .all (.all (.all (.all (.imp
  (.and (.check (one checkPR (.proj 0)))
    (.and (eqF (one (mode I) (.proj 0)) (constant 1))
      (eqF (one (env I) (.proj 0)) (.comp dynamicSetPR (args3 (.proj 3) (.proj 2) (.proj 1))))))
  (.check (one checkPR exNodePR))))))

theorem exConstructorValid (B:Nat→M→Prop)(ind:FullInduction B) : modelHolds B exConstructorRel Fin.elim0 := by
  unfold exConstructorRel
  simp only [modelHolds,modelAnd,eqModel,oneE,constE,Equations.proj,Equations.comp]
  intro x v e a
  have eq : (fun j=>Aperture.PRA.eval (args3 (.proj (3:Fin 4)) (.proj 2) (.proj 1) j) (Fin.cases a (Fin.cases e (Fin.cases v (Fin.cases x Fin.elim0)))))=push x (push v (push e Fin.elim0)) := by
    funext j;refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>z.elim0) l) k) j <;> simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,Equations.proj] <;> rfl
  rw [eq]
  have en : Aperture.PRA.eval exNodePR (Fin.cases a (Fin.cases e (Fin.cases v (Fin.cases x Fin.elim0))))=exNodeM x v e a := by
    unfold exNodePR exNodeM nodeM
    simp only [pairE,constE,Equations.proj,oneE]
    rfl
  rw [en]
  change (acceptedM a ∧ ⟦mode I,a⟧=O ∧ ⟦env I,a⟧=setDyn x v e) → acceptedM (exNodeM x v e a)
  exact fun h=>admitExDyn B ind x v e a h.1 h.2.1 h.2.2

end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open _root_.PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin
/-- Actual fixed PA theorem about the uniform existential receipt constructor. -/
theorem exConstructorDerives : PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase (exConstructorRel.compile Fin.elim0)) := by
  apply L2Logic.PAOnly.diagramComplete
  intro s
  let Dg:=s.diagram
  letI : Aperture.PRA.Ops (Number Dg):=numberOps Dg
  letI : Aperture.PRA.Model (Number Dg):=numberModel Dg
  have hz:=(ZValue Dg).symm
  have hs:=fun t=>(succValue Dg t).symm
  apply (relationTruth Dg hz hs exConstructorRel Fin.elim0).mpr
  have vv:(fun i:Fin 0=>mkNumber Dg (Fin.elim0 i))=Fin.elim0:=by funext i;exact i.elim0
  rw [vv]
  exact exConstructorValid (predicateAssignment Dg) (fullInduction Dg hz hs)
#print axioms exConstructorDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard
open Aperture.Bridge Aperture.Code Aperture.Code.BoundedReceiptGuard SigmaWitness
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

/-- Actual arithmetic atom code, computed from arbitrary model-valued raw
term codes. Boolean constructor choice is fixed in each theorem. -/
def atomRawM (l n:Bool)(t u:M) : M :=
  let q:=pairN (lit (if l then 1 else 0)) (pairN t u)
  if n then pairN (lit 4) q else q

def atomNodeM (l n:Bool)(t u e:M) := nodeM (lit (atomTag l n)) O (atomRawM l n t u) e (pairN t u)

theorem admitAtomDyn (l n:Bool)(t u e:M) (ht:Z<ₚ at1 termHeightPR t)(hu:Z<ₚ at1 termHeightPR u)
    (h:atomTruth l n (at2 termEvalPR t e) (at2 termEvalPR u e)) : acceptedM (atomNodeM l n t u e) := by
  apply admitM _ (by rw [atomNodeM,nodeMode];exact modeSmall O (.inr rfl))
  refine ⟨atomic (atomTag l n) l n,?_,?_⟩
  · cases l <;> cases n <;> simp [atomTag]
  · cases l <;> cases n <;>
      simp only [atomic,both,holdsM,unlessSyntax,runCM,runIM,termOK,runHeightM,runValueM,atom,neg,runPM,runIncM,
        Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,true_and,and_true,atomNodeM,nodeTag,nodePayload,runFM,runTM,
        fstPair,sndPair,nodeMode,nodeForm,nodeEnv,atomTag,atomRawM,atomTruth] at *
    all_goals exact ⟨ht,hu,.inr h⟩

def binRawM (disj:Bool)(a b:M) : M :=
  if disj then pairN (lit 3) (pairN (pairN (lit 4) a) b)
  else pairN (lit 4) (pairN (lit 3) (pairN a (pairN (lit 4) b)))

def binNodeM (disj:Bool)(e a b:M) := nodeM (lit (if disj then 5 else 4)) O (binRawM disj ⟦form I,a⟧ ⟦form I,b⟧) e (pairN a b)

theorem admitBinSelective (disj:Bool)(e a b:M)(aa:acceptedM a)(ba:acceptedM b)(h:if disj then (⟦mode I,a⟧=O∧⟦env I,a⟧=e)∨(⟦mode I,b⟧=O∧⟦env I,b⟧=e)
      else (⟦mode I,a⟧=O∧⟦env I,a⟧=e)∧(⟦mode I,b⟧=O∧⟦env I,b⟧=e)) : acceptedM (binNodeM disj e a b) := by
  let r:=binNodeM disj e a b
  have knz : (lit (if disj then 5 else 4):M)≠Z := by intro z;have zz:=litInjective _ 0 z;cases disj <;> contradiction
  have pl : pairN a b<ₚ r:=payloadStrictM _ _ _ _ _ knz
  have al : a<ₚ r:=leTrans (leSucc (fstSmall a b)) pl
  have bl : b<ₚ r:=leTrans (leSucc (sndSmall a b)) pl
  apply admitM r (by change at1 (mode I) (binNodeM disj e a b)<ₚ lit 2;rw [binNodeM,nodeMode];exact modeSmall O (.inr rfl))
  refine ⟨binary (if disj then 5 else 4) disj,?_,?_⟩
  · cases disj <;> simp
  · cases disj <;>
      simp only [binary,both,holdsM,unlessSyntax,runCM,runIM,runPM,runFM,runTM,truth,orE,andE,implies,neg,
        r,binNodeM,binRawM,mode,form,env,payload,tag,nodeM,fstPair,sndPair,
        Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,true_and,and_true] at *
    all_goals
      refine ⟨⟨al,aa⟩,⟨bl,ba⟩,.inr ?_⟩
      exact h

/-- Actual numerical node printer and raw arithmetic syntax. -/
def makeNode {k:Nat}(tag m f e payload:PR k):PR k := Aperture.Code.pair tag (Aperture.Code.pair m (Aperture.Code.pair f (Aperture.Code.pair e payload)))
def atomRaw {k:Nat}(l n:Bool)(a b:PR k):PR k :=
  let q:=Aperture.Code.pair (constant (if l then 1 else 0)) (Aperture.Code.pair a b)
  if n then Aperture.Code.pair (constant 4) q else q

def atomNodePR (l n:Bool):PR 3 :=
  makeNode (constant (atomTag l n)) (constant 1) (atomRaw l n (.proj 2) (.proj 1)) (.proj 0) (Aperture.Code.pair (.proj 2) (.proj 1))

def binRaw {k:Nat}(disj:Bool)(a b:PR k):PR k :=
  if disj then Aperture.Code.pair (constant 3) (Aperture.Code.pair (Aperture.Code.pair (constant 4) a) b)
  else Aperture.Code.pair (constant 4) (Aperture.Code.pair (constant 3) (Aperture.Code.pair a (Aperture.Code.pair (constant 4) b)))
def binNodePR (disj:Bool):PR 3 := makeNode (constant (if disj then 5 else 4)) (constant 1) (binRaw disj (one (form I) (.proj 1)) (one (form I) (.proj 0))) (.proj 2) (Aperture.Code.pair (.proj 1) (.proj 0))

def orR {k:Nat}(a b:Relation k):Relation k:=.imp (.neg a) b

omit [Aperture.PRA.Model M] in
theorem orRExact (B:Nat→M→Prop){k:Nat}(a b:Relation k)(v:Fin k→M):modelHolds B (orR a b) v↔modelHolds B a v∨modelHolds B b v:=by
  classical
  change ((¬modelHolds B a v)→modelHolds B b v)↔_
  by_cases h:modelHolds B a v <;> simp [h]

def atomTruthR {k:Nat}(l n:Bool)(a b:PR k):Relation k :=
  if l then if n then ltF b (inc a) else ltF a b
  else if n then orR (ltF a b) (ltF b a) else eqF a b

def atomConstructorRel (l n:Bool):Relation 0 :=
  let prem:Relation 3 := .and (ltF .zero (one termHeightPR (.proj 2)))
    (.and (ltF .zero (one termHeightPR (.proj 1)))
      (atomTruthR l n (two termEvalPR (.proj 2) (.proj 0)) (two termEvalPR (.proj 1) (.proj 0))))
  .all (.all (.all (.imp prem (.check (one checkPR (atomNodePR l n))))))

theorem atomConstructorValid (B:Nat→M→Prop)(l n:Bool) : modelHolds B (atomConstructorRel l n) Fin.elim0 := by
  unfold atomConstructorRel
  simp only [modelHolds,modelAnd,ltModel,Equations.zero,oneE,Equations.proj]
  intro t u e
  have nodeEq : Aperture.PRA.eval (atomNodePR l n) (Fin.cases e (Fin.cases u (Fin.cases t Fin.elim0)))=atomNodeM l n t u e := by
    cases l <;> cases n <;> simp only [atomNodePR,makeNode,atomRaw,atomNodeM,atomRawM,nodeM,pairE,constE,Equations.proj,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] <;> rfl
  rw [nodeEq]
  intro ⟨ht,hu,h⟩
  apply admitAtomDyn l n t u e ht hu
  cases l <;> cases n <;> simp only [atomTruthR,atomTruth,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,orRExact,ltModel,eqModel,twoE,Aperture.PRA.incE,Equations.proj] at * <;> exact h

/-- Truth introduction for a disjunction does not require a truth or
same-environment receipt for its unused branch. That branch may be the
original accepted syntax child. -/
def binSelectiveRel (disj:Bool):Relation 0 :=
  let p:Relation 3 := .and (eqF (one (mode I) (.proj 1)) (constant 1)) (eqF (one (env I) (.proj 1)) (.proj 2))
  let q:Relation 3 := .and (eqF (one (mode I) (.proj 0)) (constant 1)) (eqF (one (env I) (.proj 0)) (.proj 2))
  let prem:Relation 3 := .and (.check (one checkPR (.proj 1))) (.and (.check (one checkPR (.proj 0))) ((if disj then orR else Relation.and) p q))
  .all (.all (.all (.imp prem (.check (one checkPR (binNodePR disj))))))

theorem binSelectiveValid (B:Nat→M→Prop)(disj:Bool) : modelHolds B (binSelectiveRel disj) Fin.elim0 := by
  unfold binSelectiveRel
  simp only [modelHolds,modelAnd,eqModel,oneE,constE,Equations.proj]
  intro e a b
  have nodeEq : Aperture.PRA.eval (binNodePR disj) (Fin.cases b (Fin.cases a (Fin.cases e Fin.elim0)))=binNodeM disj e a b := by
    cases disj <;> simp only [binNodePR,makeNode,binRaw,binNodeM,binRawM,nodeM,pairE,constE,oneE,Equations.proj,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] <;> rfl
  rw [nodeEq]
  intro ⟨aa,ba,h⟩
  apply admitBinSelective disj e a b aa ba
  cases disj <;> simp only [ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,orRExact,modelAnd,eqModel,oneE,constE,Equations.proj] at * <;> exact h
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open _root_.PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin

/-- Reusable actual PA source validity transfer for a closed Relation. -/
theorem closedRelationDerives (r:Relation 0)
    (h:∀ (M:Type) [Aperture.PRA.Ops M] [Aperture.PRA.Model M] (B:Nat→M→Prop),FullInduction B→modelHolds B r Fin.elim0) : PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase (r.compile Fin.elim0)) := by
  apply L2Logic.PAOnly.diagramComplete
  intro s
  let Dg:=s.diagram
  letI : Aperture.PRA.Ops (Number Dg):=numberOps Dg
  letI : Aperture.PRA.Model (Number Dg):=numberModel Dg
  have hz:=(ZValue Dg).symm
  have hs:=fun t=>(succValue Dg t).symm
  apply (relationTruth Dg hz hs r Fin.elim0).mpr
  have vv:(fun i:Fin 0=>mkNumber Dg (Fin.elim0 i))=Fin.elim0:=by funext i;exact i.elim0
  rw [vv]
  exact h _ (predicateAssignment Dg) (fullInduction Dg hz hs)

theorem atomConstructorDerives (l n:Bool) : PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase ((atomConstructorRel l n).compile Fin.elim0)) := closedRelationDerives _ (fun _ _ _ B _=>atomConstructorValid B l n)
theorem binSelectiveDerives (disj:Bool) : PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase ((binSelectiveRel disj).compile Fin.elim0)) := closedRelationDerives _ (fun _ _ _ B _=>binSelectiveValid B disj)
#print axioms binSelectiveDerives
#print axioms atomConstructorDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard
open Aperture.Bridge Aperture.Code Aperture.Code.BoundedReceiptGuard
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

def allRawM (x b q:M) := pairN (lit 5) (pairN x (pairN (lit 3) (pairN (pairN (lit 1) (pairN (pairN Z x) b)) q)))
def allNodeM (x b a rows e:M) := nodeM (lit 7) O (allRawM x b ⟦form I,a⟧) e (pairN x (pairN b (pairN a rows)))

/-- Fixed PR test for the actual arbitrary-code child of a bounded
universal receipt. Packed parameter is (variable name, body raw code, env). -/
def childReqDynPR : PR 3 :=
  let i:=PR.proj (0:Fin 3)
  let r:=PR.proj (1:Fin 3)
  let p:=PR.proj (2:Fin 3)
  let x:=one first p
  let q:=one first (one second p)
  let e:=one second (one second p)
  eqIf (one (mode I) r) (constant 1)
    (eqIf (one (form I) r) q
      (eqIf (one (env I) r) (.comp dynamicSetPR (args3 x i e)) (one checkPR r) .zero) .zero) .zero

theorem childReqDynExact (x q e i r:M) : at3 childReqDynPR i r (pairN x (pairN q e))=O ↔
    acceptedM r ∧ ⟦mode I,r⟧=O ∧ ⟦form I,r⟧=q ∧ ⟦env I,r⟧=setDyn x i e := by
  classical
  unfold childReqDynPR at3
  simp only [eqIfE',oneE,constE,Equations.proj,Equations.zero,Equations.comp]
  have eq : (fun j=>Aperture.PRA.eval (args3 (one first (.proj (2:Fin 3))) (.proj 0) (one second (one second (.proj 2))) j) (push i (push r (push (pairN x (pairN q e)) Fin.elim0))))=push x (push i (push e Fin.elim0)) := by
    funext j
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>z.elim0) l) k) j <;>
      simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,oneE,Equations.proj,fE,gE]
    · change Aperture.PRA.Packed.F (pairN x (pairN q e))=x;rw [fstPair]
    · rfl
    · change Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (pairN x (pairN q e)))=e;rw [sndPair,sndPair]
  rw [eq]
  have qeq : at1 first (at1 second (pairN x (pairN q e)))=q:=by rw [gE,sndPair,fE,fstPair]
  simp only [mode,form,env,runFM,runTM,runIM,show push i (push r (push (pairN x (pairN q e)) Fin.elim0)) 1=r from rfl,show push i (push r (push (pairN x (pairN q e)) Fin.elim0)) 2=pairN x (pairN q e) from rfl,qeq]
  change (if Aperture.PRA.Packed.F (Aperture.PRA.Packed.G r)=lit 1 then if Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r))=q then if Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r)))=setDyn x i e then at1 checkPR r else Z else Z else Z)=O ↔ _
  by_cases a:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G r)=O <;> by_cases b:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r))=q <;> by_cases c:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r)))=setDyn x i e <;> simp [show (lit 1:M)=O from rfl,a,b,c,acceptedM,show (Z:M)≠O from Ne.symm (Equations.nz Z)]

theorem admitAllDyn (B:Nat→M→Prop)(ind:FullInduction B)(x b a e rows:M)
    (ht:Z<ₚ at1 termHeightPR b)(fresh:at2 varPR b x=Z)(aa:acceptedM a)
    (wl:at1 wordLengthPR rows=at2 termEvalPR b e)
    (wr:∀ i,i<ₚ at1 wordLengthPR rows→at3 childReqDynPR i (at2 wordGetDPR i rows) (pairN x (pairN ⟦form I,a⟧ e))=O) :
    acceptedM (allNodeM x b a rows e) := by
  let r:=allNodeM x b a rows e
  let payloadM:=pairN x (pairN b (pairN a rows))
  have pl : payloadM<ₚ r:=payloadStrictM _ _ _ _ _ (fun z=>by have h:=litInjective 7 0 z;contradiction)
  have rl : rows<ₚ r:=leTrans (leSucc (leTrans (sndSmall a rows) (leTrans (sndSmall b _) (sndSmall x _)))) pl
  have al : a<ₚ r:=leTrans (leSucc (leTrans (fstSmall a rows) (leTrans (sndSmall b _) (sndSmall x _)))) pl
  apply admitM r (by change at1 (mode I) (allNodeM x b a rows e)<ₚ lit 2;rw [allNodeM,nodeMode];exact modeSmall O (.inr rfl))
  refine ⟨universal,by simp,?_⟩
  simp only [universal,both,holdsM,unlessSyntax,runCM,runIM,termOK,runHeightM,runValueM,boundedE,forallE,implies,atom,runPM,runFM,runTM,runLenM,
    r,allNodeM,allRawM,nodeM,mode,form,env,tag,payload,fstPair,sndPair,show (lit 0:M)=Z from rfl,true_and,and_true]
  refine ⟨ht,?_,⟨by simpa only [r,allNodeM,allRawM,nodeM,form,runFM,runTM,runIM] using al,aa⟩,.inr ⟨wl,?_⟩⟩
  · change at1 (two varPR _ _) _=lit 0
    rw [show (lit 0:M)=Z from rfl]
    unfold at1
    rw [twoE]
    change at2 varPR (at1 (F (T (T (T (T (T I)))))) _) (at1 (F (T (T (T (T I))))) _)=Z
    simpa only [runFM,runTM,runIM,fstPair,sndPair] using fresh
  · intro i hi
    let c:=at2 wordGetDPR i rows
    have ic:i<ₚ at1 wordLengthPR rows:=wl.symm ▸ hi
    obtain ⟨ca,cm,cf,ce⟩ := (childReqDynExact x ⟦form I,a⟧ e i c).mp (wr i ic)
    have cl : c<ₚ r:=leTrans (leSucc (getLe i rows)) rl
    refine ⟨?_,?_,?_,?_⟩
    · exact ⟨by simpa [r,allNodeM,allRawM,c,show one I second=up I from rfl,runUpM,runGetM,nodeM,fstPair,sndPair,form] using cl,by simpa [r,allNodeM,allRawM,c,runUpM,runGetM,fstPair,sndPair] using ca⟩
    · have cm' : Aperture.PRA.Packed.F (Aperture.PRA.Packed.G c)=lit 1:=by change _=O;simpa [mode] using cm
      simpa [r,allNodeM,allRawM,c,runUpM,runGetM,fstPair,sndPair,mode] using cm'
    · simpa [r,allNodeM,allRawM,c,runUpM,runGetM,fstPair,sndPair,form] using cf
    · apply envCheckDynIntro B ind
      simpa [r,allNodeM,allRawM,c,runUpM,runGetM,fstPair,sndPair,env] using ce

/-- Internal collection gives one actual bounded-all receipt from arbitrary
model-valued term code, binder, child syntax receipt, and environment. -/
theorem collectAllDyn (B:Nat→M→Prop)(ind:FullInduction B)(x b a e:M)
    (ht:Z<ₚ at1 termHeightPR b)(fresh:at2 varPR b x=Z)(aa:acceptedM a)
    (each:∀ i,i<ₚ at2 termEvalPR b e→∃ r,at3 childReqDynPR i r (pairN x (pairN ⟦form I,a⟧ e))=O) :
    ∃ rows,acceptedM (allNodeM x b a rows e) := by
  obtain ⟨w,wl,wr⟩:=collectRows B ind childReqDynPR (at2 termEvalPR b e) (pairN x (pairN ⟦form I,a⟧ e)) each
  exact ⟨w,admitAllDyn B ind x b a e w ht fresh aa wl (fun i hi=>wr i (wl ▸ hi))⟩
#print axioms collectAllDyn
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

def allRaw {k:Nat}(x b q:PR k) := Aperture.Code.pair (constant 5) (Aperture.Code.pair x (Aperture.Code.pair (constant 3) (Aperture.Code.pair (Aperture.Code.pair (constant 1) (Aperture.Code.pair (Aperture.Code.pair .zero x) b)) q)))
def allNodePR : PR 5 :=
  let rows:PR 5:=.proj 0
  let e:PR 5:=.proj 1
  let a:PR 5:=.proj 2
  let b:PR 5:=.proj 3
  let x:PR 5:=.proj 4
  makeNode (constant 7) (constant 1) (allRaw x b (one (form I) a)) e (Aperture.Code.pair x (Aperture.Code.pair b (Aperture.Code.pair a rows)))

def allConstructorRel : Relation 0 :=
  let each : Relation 4 := .all (.imp (ltF (.proj 0) (two termEvalPR (.proj 3) (.proj 1)))
    (.ex (.check (.comp childReqDynPR (args3 (.proj 1) (.proj 0) (Aperture.Code.pair (.proj 5) (Aperture.Code.pair (one (form I) (.proj 3)) (.proj 2))))))))
  let prem : Relation 4 := .and (ltF .zero (one termHeightPR (.proj 2)))
    (.and (eqF (two varPR (.proj 2) (.proj 3)) .zero)
      (.and (.check (one checkPR (.proj 1))) each))
  .all (.all (.all (.all (.imp prem (.ex (.check (one checkPR allNodePR)))))))

theorem allConstructorValid (B:Nat→M→Prop)(ind:FullInduction B) : modelHolds B allConstructorRel Fin.elim0 := by
  unfold allConstructorRel
  simp only [modelHolds,modelAnd,modelEx,ltModel,eqModel,oneE,twoE,Equations.comp,Equations.proj,Equations.zero]
  intro x b a e
  rintro ⟨ht,fresh,aa,heach⟩
  have each (i:M) (hi:i<ₚ at2 termEvalPR b e) : ∃ r,at3 childReqDynPR i r (pairN x (pairN ⟦form I,a⟧ e))=O := by
    obtain ⟨r,hr⟩:=heach i hi
    have eq : (fun j=>Aperture.PRA.eval (args3 (.proj (1:Fin 6)) (.proj 0) (Aperture.Code.pair (.proj 5) (Aperture.Code.pair (one (form I) (.proj 3)) (.proj 2))) j) (Fin.cases r (Fin.cases i (Fin.cases e (Fin.cases a (Fin.cases b (Fin.cases x Fin.elim0)))))))=push i (push r (push (pairN x (pairN ⟦form I,a⟧ e)) Fin.elim0)) := by
      funext j
      refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>z.elim0) l) k) j <;> simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,pairE,oneE,Equations.proj] <;> rfl
    rw [eq] at hr
    exact ⟨r,hr⟩
  obtain ⟨rows,ok⟩:=collectAllDyn B ind x b a e ht fresh aa each
  refine ⟨rows,?_⟩
  have nodeEq : Aperture.PRA.eval allNodePR (Fin.cases rows (Fin.cases e (Fin.cases a (Fin.cases b (Fin.cases x Fin.elim0)))))=allNodeM x b a rows e := by
    unfold allNodePR makeNode allRaw allNodeM allRawM nodeM
    simp only [pairE,constE,oneE,Equations.proj,Equations.zero]
    rfl
  rw [nodeEq]
  exact ok
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open _root_.PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
/-- Fixed original PA proof of the generic bounded universal receipt
constructor. All parameters are model numerals quantified in one formula. -/
theorem allConstructorDerives : PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase (allConstructorRel.compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B ind=>allConstructorValid B ind)
#print axioms allConstructorDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
