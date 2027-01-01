import PASigmaReceiptModel436.SourceDerivation
import PALogic.NumericCheck.PASubstPR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.L2
open SigmaWitness
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] verifyPR

/-- The verifier is fixed; the original formula code is a single free
arithmetic parameter, not a different PR interpreter or proof system. -/
def receiptFamily : Relation 1 :=
  .all (.ex (.check (.comp verifyPR (args3 (.proj (2:Fin 3))
    (packTwoPR (.proj (1:Fin 3)) (one first (.proj 0))) (one second (.proj 0))))))

def templateL2 : L2Logic.L2.Form := receiptFamily.compile (fun _=>.var 0)
def templatePA : PALogic.Spec.PA.Form := L2Logic.PAOnly.erase templateL2

def templateInstance (f:Nat) : PALogic.Spec.PA.Form := templatePA.subst 0 (.num f)

theorem familyExact (B:Nat→M→Prop)(f:M) :
    modelHolds B receiptFamily (fun _=>f)↔∀ n:M,∃ z:M,at3 verifyPR f (packTwoM n (Aperture.PRA.Packed.F z)) (Aperture.PRA.Packed.G z)=O := by
  unfold receiptFamily
  simp only [modelHolds,modelEx,Equations.comp]
  apply forall_congr' fun n=>exists_congr fun z=>?_
  have eq : (fun i=>Aperture.PRA.eval (args3 (.proj (2:Fin 3)) (packTwoPR (.proj (1:Fin 3)) (one first (.proj 0))) (one second (.proj 0)) i) (Fin.cases z (Fin.cases n (fun _=>f))))=push f (push (packTwoM n (Aperture.PRA.Packed.F z)) (push (Aperture.PRA.Packed.G z) Fin.elim0)) := by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>l.elim0) k) j) i <;>
      simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,constE,packTwoExact,oneE,Equations.proj,fE,gE] <;> rfl
  rw [eq]
  rfl

theorem familyFixedParity (B:Nat→M→Prop)(f:PALogic.Spec.PA.Form) : modelHolds B receiptFamily (fun _=>lit (encodeFormula f)) ↔ modelHolds B (receiptRel f) Fin.elim0 :=
  (familyExact B _).trans (receiptRelExact B f).symm

/-- Closed numeral instances are capture-safe in the original compiler. -/
private theorem closedSafe (x:Nat)(t:Term)(h:t.vars=[])(p:L2Logic.L2.Form):SafeSubst0 x t p:=by
  induction p with
  | eq | lt | mem=>trivial
  | imp _ _ ih jh=>exact ⟨ih,jh⟩
  | neg _ ih=>exact ih
  | all1 _ _ ih=>exact ih
  | all0 y _ ih =>
    by_cases e:y=x
    · exact .inl e
    · exact .inr ⟨by simp [h],ih⟩

theorem actualTemplateReceiptDerives (b:Body) (h:PALogic.Spec.PA.Derives (.all 0 (.ex 1 b.form))) : PALogic.Spec.PA.Derives (templateInstance (encodeFormula b.form)) := by
  unfold templateInstance templatePA
  rw [←L2Logic.PAOnly.eraseSub0]
  apply L2Logic.PAOnly.diagramComplete
  intro s
  let Dg:=s.diagram
  letI : Aperture.PRA.Ops (PAProofReplay.L2Logic.ACA0.ArithmeticHenkin.Number Dg) := PAProofReplay.L2Logic.ACA0.ArithmeticHenkin.numberOps Dg
  letI : Aperture.PRA.Model (PAProofReplay.L2Logic.ACA0.ArithmeticHenkin.Number Dg) := PAProofReplay.L2Logic.ACA0.ArithmeticHenkin.numberModel Dg
  open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin in
  have hz := (ZValue Dg).symm
  open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin in
  have hs := fun t=>(succValue Dg t).symm
  let f:=encodeFormula b.form
  let t:=Term.num f
  have safe : SafeSubst0 0 t templateL2:=closedSafe 0 _ (PALogic.PATrace.vars_num f) _
  change Dg.Has (templateL2.subst0 0 t)
  open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin in
  have trans := Dg.iffDerivation (fun Γ=>PAProofReplay.L2Logic.Arithmetized.Relation.compileSubstDerives receiptFamily (fun _=>.var 0) 0 t safe (Γ:=Γ))
  apply trans.mpr
  have eq : (fun _ : Fin 1=>(Term.var 0).subst 0 t)=(fun _=>t):=by funext i;rfl
  rw [eq]
  open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin in
  apply (relationTruth Dg hz hs receiptFamily (fun _=>t)).mpr
  open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin in
  have num : ∀ k, mkNumber Dg (Term.num k)=lit k := by
    intro k;induction k with
    | zero=>exact hz
    | succ k ih=>change mkNumber Dg (.succ (.num k))=S (lit k);rw [hs,ih];rfl
  rw [show t=Term.num f from rfl,num]
  open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin in
  exact (familyFixedParity (predicateAssignment Dg) b.form).mpr (receiptTotalM (predicateAssignment Dg) (fullInduction Dg hz hs) b h)

/-- Primitive-recursive numerical printer for the canonical raw numeral. -/
def numRawPR : PR 1 := .recN (constant (termCode .zero)) (Aperture.Code.pair (constant 2) (.proj 0))

theorem numRawExact (f:Nat) : Aperture.Code.unary numRawPR f=termCode (Term.num f) := by
  induction f with
  | zero=>rfl
  | succ f ih=>
    change (Aperture.Code.pair (constant 2) (.proj 0)).eval (cons (Aperture.Code.unary numRawPR f) (cons f Fin.elim0))=termCode (.succ (.num f))
    rw [runPair,runConstant,termCode]
    change pair 2 (Aperture.Code.unary numRawPR f)=pair 2 (termCode (.num f))
    rw [ih]

def instanceRawPR : PR 1 := two formSubPR (constant (formCode templatePA)) (Aperture.Code.pair (constant 0) numRawPR)
def templateCodePR : PR 1 := Aperture.Code.pair (one formHeightPR instanceRawPR) instanceRawPR

theorem instanceRawExact (f:Nat) : Aperture.Code.unary instanceRawPR f=formCode (templateInstance f) := by
  unfold instanceRawPR Aperture.Code.unary
  rw [runTwo,runConstant,runPair,runConstant]
  change Aperture.Bridge.test formSubPR (formCode templatePA) (pair 0 (Aperture.Code.unary numRawPR f))=_
  rw [numRawExact]
  exact formSubExact templatePA 0 (.num f)

theorem templateCodeExact (f:Nat) : Aperture.Code.unary templateCodePR f=encodeFormula (templateInstance f) := by
  unfold templateCodePR Aperture.Code.unary
  rw [runPair,runOne]
  change pair (Aperture.Code.unary formHeightPR (Aperture.Code.unary instanceRawPR f)) (Aperture.Code.unary instanceRawPR f)=_
  rw [instanceRawExact,formHeightExact]
  rfl
theorem actualTemplateDerivesOfSigma {f:PALogic.Spec.PA.Form} (hf:BeeperPA.CutElim.Sigma1Form f)
    (h:PALogic.Spec.PA.Derives (.all 0 (.ex 1 f))) : PALogic.Spec.PA.Derives (templateInstance (encodeFormula f)) := by
  obtain ⟨b,rfl⟩:=(sigmaExact f).mp hf
  exact actualTemplateReceiptDerives b h

theorem templateCertificateExists {f:PALogic.Spec.PA.Form} (hf:BeeperPA.CutElim.Sigma1Form f) (c:Nat)
    (h:Aperture.Bridge.test Certificate.NumericalCheck.checkedPR c (encodeFormula (.all 0 (.ex 1 f)))=1) :
    ∃ z:Nat,Aperture.Bridge.test Certificate.NumericalCheck.checkedPR z (Aperture.Code.unary templateCodePR (encodeFormula f))=1 := by
  obtain ⟨d,q,_,hq,ha⟩:=(Certificate.NumericalCheck.checkedExactRaw _ _).mp h
  have eq : q=.all 0 (.ex 1 f) := by
    have hh:=congrArg decodeFormula hq
    simpa only [decodeFormula_encode,Option.some.injEq] using hh
  subst q
  obtain ⟨out,valid,con⟩:=Certificate.complete (actualTemplateDerivesOfSigma hf (Certificate.accepts_sound ha))
  rw [templateCodeExact]
  exact ⟨out.encode,(Certificate.NumericalCheck.checkedExactRaw _ _).mpr ⟨out,templateInstance (encodeFormula f),rfl,rfl,valid,con⟩⟩
#print axioms templateCertificateExists
#print axioms actualTemplateReceiptDerives
#print axioms templateCodeExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
