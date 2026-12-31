import PRAL2BridgeMathlib436.LiteralClosedArithmetic
import PRAL2BridgeMathlib436.LiteralCompleteSoundness
import L2Logic.ACA0PAEmbedding

/-! Any actual ACA0 derivation with the harmless fixed arithmetic
extra 0=0 yields literal coded satisfaction at all assignments in
a source compositional model. The proof goes through the actual
canonical certificate encoding, the numerical PR verifier, and
the proved object-verifier soundness theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open L2Logic.ACA0 L2Logic.ACA0.Certificate
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem constantGraphLiteral {m:Nat}(c:Nat)(ts:Fin m→Term):
    D T Γ (graph (constant c) ts (.num c)):=by
  induction c with
  | zero=>exact eqRefl _
  | succ c ih=>exact graphCompIntro .succ (fun _=>constant c) ts (fun _=>.num c) (.num (c+1)) (fun _=>ih) (eqRefl _)

def harmlessExtra : PALogic.Spec.PA.Form:=.eq .zero .zero
def harmlessTheory (p:L2Logic.L2.Form):Prop:=p=ofPA harmlessExtra

theorem literalCodedTheorem {R S:Nat}(h:ModelClauses T Γ R S)(p:L2Logic.L2.Form)
    (d:L2Logic.ACA0.Derives harmlessTheory p)(a b:Term):
    D T Γ (satAt S (.num (formCode p)) a b):=by
  let e:=ofPA harmlessExtra
  have et:∀ p,decide (p=e)=true↔harmlessTheory p:=by intro p;simp [harmlessTheory,e]
  obtain ⟨c,ok⟩:=Certificate.acceptsComplete et d
  let n:=Certificate.encode c
  have chk:Certificate.checkNat (fun p=>decide (p=e)) n p=true:=
    (Certificate.checkNatExact et n p).mpr ⟨c,rfl,ok⟩
  let xs:Fin 3→Nat:=cons (formCode e) (cons n (cons (formCode p) Fin.elim0))
  have value:checkRawLiteral.eval xs=1:=by
    change step3 checkRawLiteral (formCode e) n (formCode p)=1
    rw [checkRawLiteralCertificate,chk];rfl
  have dg:=L2Logic.prNumeralDerivesACA0 (T:=T) checkRawLiteral xs
  have eq:(fun i=>Term.num (xs i))=terms3 (.num (formCode e)) (.num n) (.num (formCode p)):=by
    funext i
    exact Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun z=>Fin.elim0 z) l) k) i
  change L2Logic.ACA0.Derives T (graph checkRawLiteral (fun i=>Term.num (xs i)) (.num (checkRawLiteral.eval xs))) at dg
  rw [eq,value] at dg
  have he:D T Γ (ofPA harmlessExtra):=eqRefl .zero
  have textra:ExtraTruth T Γ S (.num (formCode e)):=by
    intro u v
    let ts:=terms2 u v
    have q:=(fixedClosedArithmeticRead (instanceRules h) harmlessExtra (by rfl) (.proj 0) (.proj 1) ts).mpr he
    exact (satValue S (fixedCode harmlessExtra) (.proj 0) (.proj 1) ts (.num (formCode e)) u v
      (constantGraphLiteral _ ts) (eqRefl _) (eqRefl _)).mp q
  exact certificateSound h (.num (formCode e)) (.num n) (.num (formCode p)) a b textra (lift dg)

#print axioms literalCodedTheorem
end L2Logic.CodedOmega.Literal.L2Transfer
