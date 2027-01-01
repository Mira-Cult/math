import PASigmaReceiptModel436.PASoundness
import PALogic.NumericCheck.PACertificateRaw
import PAHenkinReplay436.PAFullInduction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.WordIndex
open Aperture.Code Aperture.Bridge SigmaWitness
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

/-- Original packed environment with variable 0=n and variable 1=w. -/
def packTwoM (n w:M) := consN n (consN w Z)

def packTwoPR {k:Nat} (a b:PR k) : PR k := inc (Aperture.Code.pair a (inc (Aperture.Code.pair b .zero)))

theorem packTwoExact {k:Nat}(a b:PR k)(xs:Fin k→M) : Aperture.PRA.eval (packTwoPR a b) xs=packTwoM (Aperture.PRA.eval a xs) (Aperture.PRA.eval b xs) := by
  unfold packTwoPR;rw [Aperture.PRA.incE,pairE,Aperture.PRA.incE,pairE,Equations.zero];rfl

theorem packedTwoEnv (n w:M) : packedEnv (packTwoM n w)=((packedEnv (Z:M)).update 0 n).update 1 w := by
  funext i
  unfold packedEnv packTwoM PALogic.Spec.PA.NumericSyntax.Model.General.Env.update
  cases i with
  | zero => simp only [Nat.zero_ne_one,ite_false,ite_true];exact WordIndex.getZero _ _
  | succ i=>cases i with
    | zero=>simp only [Nat.succ_eq_add_one,ite_true];change at2 wordGetDPR (S Z) (consN n (consN w Z))=w;rw [WordIndex.getSucc,WordIndex.getZero]
    | succ i=>
      change at2 wordGetDPR (S (S (lit i))) (consN n (consN w Z))= (if i+2=1 then w else if i+2=0 then n else at2 wordGetDPR (S (S (lit i))) Z)
      simp only [show i+2≠1 by omega,show i+2≠0 by omega,ite_false,WordIndex.getSucc,getNilM]

/-- The target uses one packed existential (witness, receipt), and exactly
 the previously verified original Σ₁ receipt checker. -/
def receiptRel (f:Form) : Relation 0 :=
  .all (.ex (.check (.comp verifyPR (args3 (constant (encodeFormula f))
    (packTwoPR (.proj (1:Fin 2)) (one first (.proj 0))) (one second (.proj 0))))))

def receiptSentence (f:Form) : Form := L2Logic.PAOnly.erase ((receiptRel f).compile Fin.elim0)

theorem receiptRelExact (B:Nat→M→Prop)(f:Form) :
    modelHolds B (receiptRel f) Fin.elim0↔∀ n:M,∃ z:M,at3 verifyPR (lit (encodeFormula f)) (packTwoM n (Aperture.PRA.Packed.F z)) (Aperture.PRA.Packed.G z)=O := by
  unfold receiptRel
  simp only [modelHolds,modelEx,Equations.comp]
  apply forall_congr' fun n=>exists_congr fun z=>?_
  have eq : (fun i=>Aperture.PRA.eval (args3 (constant (encodeFormula f)) (packTwoPR (.proj (1:Fin 2)) (one first (.proj 0))) (one second (.proj 0)) i) (Fin.cases z (Fin.cases n Fin.elim0))) = push (lit (encodeFormula f)) (push (packTwoM n (Aperture.PRA.Packed.F z)) (push (Aperture.PRA.Packed.G z) Fin.elim0)) := by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>l.elim0) k) j) i <;>
      simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,constE,packTwoExact,oneE,Equations.proj,fE,gE] <;> rfl
  rw [eq]
  rfl

theorem receiptTotalM (B:Nat→M→Prop)(ind:FullInduction B)(b:Body)
    (h:PALogic.Spec.PA.Derives (.all 0 (.ex 1 b.form))) : modelHolds B (receiptRel b.form) Fin.elim0 := by
  apply (receiptRelExact B b.form).mpr
  intro n
  have ht:=paSoundM B ind h Z
  change ∀ n,¬∀ w,¬ PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds (((packedEnv (Z:M)).update 0 n).update 1 w) b.form at ht
  obtain ⟨w,hw⟩:=Classical.not_forall_not.mp (ht n)
  have hb:truthM b (packTwoM n w):=by unfold truthM;rw [packedTwoEnv];exact hw
  obtain ⟨r,hr⟩:=fixedReceiptIntro B ind b _ hb
  exact ⟨pairN w r,by rw [fstPair,sndPair];exact hr⟩

end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open _root_.PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model SigmaWitness
open L2Logic.L2 PAProofReplay.L2Logic.ACA0.ArithmeticHenkin
/-- Actual PA source derivation transformation: the original accepted PA
proof of ∀n∃w b(n,w) is turned into a PA proof of the explicit receipt
acceptance sentence, with the *same* original canonical body code and
packed two-variable environment. No standard-model soundness implication
is substituted for source derivability. -/
theorem actualReceiptDerives (b:Body) (h:Derives (.all 0 (.ex 1 b.form))) : Derives (receiptSentence b.form) := by
  unfold receiptSentence
  apply L2Logic.PAOnly.diagramComplete
  intro s
  let Dg:=s.diagram
  letI : Aperture.PRA.Ops (Number Dg) := numberOps Dg
  letI : Aperture.PRA.Model (Number Dg) := numberModel Dg
  have hz := (ZValue Dg).symm
  have hs := fun t=>(succValue Dg t).symm
  apply (relationTruth Dg hz hs (receiptRel b.form) Fin.elim0).mpr
  have ha := receiptTotalM (predicateAssignment Dg) (fullInduction Dg hz hs) b h
  have vv : (fun i:Fin 0=>mkNumber Dg (Fin.elim0 i))=Fin.elim0:=by funext i;exact i.elim0
  rw [vv]
  exact ha
theorem actualReceiptDerivesOfSigma {f:Form} (hf:BeeperPA.CutElim.Sigma1Form f)
    (h:Derives (.all 0 (.ex 1 f))) : Derives (receiptSentence f) := by
  obtain ⟨b,rfl⟩:=(sigmaExact f).mp hf
  exact actualReceiptDerives b h

/-- Raw admitted original proof-code input, actual receipt-sentence
certificate existence. No effective or weak-base proof selector asserted. -/
theorem actualReceiptCertificateExists {f:Form} (hf:BeeperPA.CutElim.Sigma1Form f) (c:Nat)
    (h:Aperture.Bridge.test Certificate.NumericalCheck.checkedPR c (encodeFormula (.all 0 (.ex 1 f)))=1) :
    ∃ z:Nat,Aperture.Bridge.test Certificate.NumericalCheck.checkedPR z (encodeFormula (receiptSentence f))=1 := by
  obtain ⟨d,q,_,hq,ha⟩:=(Certificate.NumericalCheck.checkedExactRaw _ _).mp h
  have eq : q=.all 0 (.ex 1 f) := by
    have hh:=congrArg decodeFormula hq
    simpa only [decodeFormula_encode,Option.some.injEq] using hh
  subst q
  have hd:=actualReceiptDerivesOfSigma hf (Certificate.accepts_sound ha)
  obtain ⟨out,valid,con⟩:=Certificate.complete hd
  exact ⟨out.encode,(Certificate.NumericalCheck.checkedExactRaw _ _).mpr ⟨out,receiptSentence f,rfl,rfl,valid,con⟩⟩
#print axioms actualReceiptDerives
#print axioms actualReceiptCertificateExists
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
