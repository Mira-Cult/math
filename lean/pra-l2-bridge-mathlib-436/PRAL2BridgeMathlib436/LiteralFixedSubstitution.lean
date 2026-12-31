import PRAL2BridgeMathlib436.LiteralSubstitutionSound
import PRAL2BridgeMathlib436.LiteralFormulaScopeSound
import PRAL2BridgeMathlib436.LiteralArithmeticReadback
import L2LogicMathlib436.SyntaxChecks

/-! Fixed-formula code substitution and computed assignment extensional
satisfaction, in the original literal source proof calculus. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def fixedL2Code {m:Nat}(p:L2.Form):PR m:=constant (formCode p)

theorem fixedSafeModel {M:Type}[Ops M][Model M](p:L2.Form)(x:Nat)(t:Term)(safe:SafeSubst0 x t p):
    safeM true (lit x) (lit (termCode t)) (lit (formCode p))=(O:M):=by
  have z: safeNum (x,termCode t) (formCode p)=true:=(safeNum_code _ _ _).mpr ((L2Logic.ACA0.safe0_exact _ _ _).mpr safe)
  let xs:=Aperture.Bridge.cons (pair x (termCode t)) (Aperture.Bridge.cons (formCode p) Fin.elim0)
  have q:=evalStandard (M:=M) safeNumLiteral xs
  have ex:safeNumLiteral.eval xs=1:=by
    change test safeNumLiteral (pairParameter (x,termCode t)) (formCode p)=1
    rw [safeNumLiteralExact,z];rfl
  rw [ex] at q
  unfold safeM safePR at2
  simp only [ite_true] 
  rw [←litPair]
  have eq:(fun i:Fin 2=>(lit (xs i):M))=Aperture.PRA.push (lit (pair x (termCode t))) (Aperture.PRA.push (lit (formCode p)) Fin.elim0):=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rwa [eq] at q

theorem fixedSubFormModel {M:Type}[Ops M][Model M](p:L2.Form)(x:Nat)(t:Term):
    subFormM true (lit x) (lit (termCode t)) (lit (formCode p))=(lit (formCode (p.subst0 x t)):M):=by
  let xs:=Aperture.Bridge.cons (pair x (termCode t)) (Aperture.Bridge.cons (formCode p) Fin.elim0)
  have q:=evalStandard (M:=M) sub0Literal xs
  have ex:sub0Literal.eval xs=formCode (p.subst0 x t):=by
    change test sub0Literal (pairParameter (x,termCode t)) (formCode p)=_
    rw [sub0LiteralExact,sub0Raw_code]
  rw [ex] at q
  unfold subFormM subPR at2
  simp only [ite_true]
  rw [←litPair]
  have eq:(fun i:Fin 2=>(lit (xs i):M))=Aperture.PRA.push (lit (pair x (termCode t))) (Aperture.PRA.push (lit (formCode p)) Fin.elim0):=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rwa [eq] at q

theorem fixedSubstitutionGuard {m:Nat}(p:L2.Form)(x:Nat)(t:Term)(safe:SafeSubst0 x t p)(ts:Fin m→Term):
    D T Γ (graph (subGuard true (fixedL2Code p) (constant x) (constant (termCode t))) ts (.num 1)):=by
  apply graphFromModelPredicateImp (constant 1) _ ?_ ts
    (graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _))
  intro M _ _ xs _
  apply (subGuardIff true _ _ _ xs).mpr
  simp only [fixedL2Code,constE]
  exact ⟨fixedFormValid _,fun _=>fixedTermValid _,fun h=>Equations.nz Z ((fixedSafeModel p x t safe).symm.trans h)⟩

theorem fixedL2Substitution {R S m:Nat}(h:InstanceRules T Γ R S)(p:L2.Form)(x:Nat)(t:Term)
    (safe:SafeSubst0 x t p)(a b:PR m)(ts:Fin m→Term):
    D T Γ ((satCode S (fixedL2Code (p.subst0 x t)) a b).compile ts)↔
      D T Γ ((satCode S (fixedL2Code p) (subAProg true (constant x) (constant (termCode t)) a) b).compile ts):=by
  have q:=computedSubstitutionIff h true (fixedL2Code p) (constant x) (constant (termCode t)) a b ts
    (fixedSubstitutionGuard p x t safe ts)
  have eq:=satCodeCongr (T:=T) (Γ:=Γ) S (fixedL2Code (p.subst0 x t))
      (subResult true (fixedL2Code p) (constant x) (constant (termCode t))) a b ts (by
        intro M _ _ xs
        rw [subResultModel]
        simp only [fixedL2Code,constE]
        exact (fixedSubFormModel p x t).symm)
  exact eq.trans q

#print axioms fixedL2Substitution
end L2Logic.CodedOmega.Literal.L2Transfer
