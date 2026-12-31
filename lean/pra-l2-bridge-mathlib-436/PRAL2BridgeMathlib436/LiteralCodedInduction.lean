import PRAL2BridgeMathlib436.LiteralComputedTheorem
import PRAL2BridgeMathlib436.LiteralSatInputCompose
import L2Logic.ArithmeticLeastWitness

/-! Internal induction over the coded satisfaction of an arbitrary
fixed L2 formula. The base and successor are literal source
derivations, not supplied semantic truths. No absoluteness of
second-order quantification is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def numberedAssignment (x:Nat):PR 1:=L2Logic.Arithmetized.push (constant x) (.proj 0) .zero
def codedInductionRelation (S x:Nat)(p:L2Logic.L2.Form):Relation 1:=
  satCode S (fixedL2Code p) (numberedAssignment x) .zero

theorem numberedAssignmentModel {M:Type}[Ops M][Model M](x:Nat)(xs:Fin 1→M):
    eval (numberedAssignment x) xs=updateWord (lit x) (xs 0) Z:=by
  simp only [numberedAssignment,L2Logic.Arithmetized.push,incE,pairE,Equations.proj,Equations.zero,constE];rfl

theorem codedInductionBase {R S:Nat}(h:ModelClauses T Γ R S)(p:L2Logic.L2.Form)(x:Nat)
    (base:L2Logic.ACA0.Derives harmlessTheory (p.subst0 x .zero)):
    D T Γ ((codedInductionRelation S x p).compile (fun _=>.zero)):=by
  let ts:Fin 0→Term:=Fin.elim0
  let us:Fin 1→Term:=fun _=>.zero
  let gs:Fin 1→PR 0:=fun _=>.zero
  let a:PR 0:=subAProg true (constant x) (constant (termCode .zero)) .zero
  let b:PR 0:=.comp (numberedAssignment x) gs
  have q:=literalComputedTheorem h (p.subst0 x .zero) base .zero .zero ts
  have d:= (fixedL2Substitution (instanceRules h) p x .zero (safeNumZero _ _) .zero .zero ts).mp q
  have s: D T Γ ((satCode S (fixedL2Code p) b (.comp (.zero:PR 1) gs)).compile ts):=
    (computedScopeFromModel (instanceRules h) p a .zero b (.comp (.zero:PR 1) gs) ts (by
      intro M _ _ xs i
      have ae:eval a xs=updateWord (lit x) Z Z:=by
        change eval (subAProg true (constant x) (constant (termCode .zero)) .zero) xs=_
        rw [subAProgModel];simp only [subUpdateA,ite_true,constE,Equations.zero]
        rw [termCode,litCodeOne]
        exact congrArg (fun z=>updateWord (lit x) z Z) (termEvalZero Z)
      have be:eval b xs=updateWord (lit x) Z Z:=by
        change eval (.comp (numberedAssignment x) (fun _=>.zero)) xs=_
        rw [Equations.comp,numberedAssignmentModel,Equations.zero]
      rw [ae,be,Equations.zero,Equations.comp,Equations.zero]
      exact ⟨rfl,rfl⟩)).mp d
  have s':D T Γ ((satCode S (.comp (fixedL2Code p : PR 1) gs) b (.comp (.zero:PR 1) gs)).compile ts):=
    (satCodeCongr S (fixedL2Code p) (.comp (fixedL2Code p : PR 1) gs) b (.comp (.zero:PR 1) gs) ts
      (by intro M _ _ xs;simp [fixedL2Code,constE,Equations.comp])).mp s
  exact (satInputCompose S (fixedL2Code p) (numberedAssignment x) .zero gs ts us (fun i=>eqRefl _)).mp s'

theorem codedInductionStep {R S:Nat}(h:ModelClauses T Γ R S)(p:L2Logic.L2.Form)(x:Nat)(v:Term)
    (step:L2Logic.ACA0.Derives harmlessTheory (.imp p (p.subst0 x (.succ (.var x)))))
    (old:D T Γ ((codedInductionRelation S x p).compile (fun _=>v))):
    D T Γ ((codedInductionRelation S x p).compile (fun _=>.succ v)):=by
  let ts:Fin 1→Term:=fun _=>v
  let us:Fin 1→Term:=fun _=>.succ v
  let gs:Fin 1→PR 1:=fun _=>inc (.proj 0)
  let a:=numberedAssignment x
  let p':=p.subst0 x (.succ (.var x))
  let updated:=subAProg true (constant x) (constant (termCode (.succ (.var x)))) a
  let b:PR 1:=.comp a gs
  have q:=literalComputedTheorem h (.imp p p') step a .zero ts
  have d:= (fixedL2ImpSat S p p' a .zero ts).mp q
  have e:=computedMP (instanceRules h) (fixedL2Code p) (fixedL2Code p') a .zero ts
    (fixedL2CodeValid p ts) (fixedL2CodeValid p' ts) d old
  have next:=(fixedL2Substitution (instanceRules h) p x (.succ (.var x)) (safeNumSuccSelf _ _) a .zero ts).mp e
  have s: D T Γ ((satCode S (fixedL2Code p) b (.comp (.zero:PR 1) gs)).compile ts):=
    (computedScopeFromModel (instanceRules h) p updated .zero b (.comp (.zero:PR 1) gs) ts (by
      intro M _ _ xs i
      have ae:eval updated xs=updateWord (lit x) (Aperture.PRA.S (xs 0)) (updateWord (lit x) (xs 0) Z):=by
        change eval (subAProg true (constant x) (constant (termCode (.succ (.var x)))) (numberedAssignment x)) xs=_
        rw [subAProgModel,numberedAssignmentModel]
        simp only [subUpdateA,ite_true,constE,termCode,litCodeOne,termEvalSucc,termEvalVar]
        change updateWord (lit x) (Aperture.PRA.S (lookupM (updateWord (lit x) (xs 0) Z) (lit x))) _=_
        rw [lookupUpdate,ite_eq_left rfl]
      have be:eval b xs=updateWord (lit x) (Aperture.PRA.S (xs 0)) Z:=by
        change eval (.comp (numberedAssignment x) (fun _=>inc (.proj 0))) xs=_
        rw [Equations.comp,numberedAssignmentModel,incE,Equations.proj]
      rw [ae,be,Equations.zero,Equations.comp,Equations.zero]
      exact ⟨lookupShadow _ _ _ _ _,rfl⟩)).mp next
  have s':D T Γ ((satCode S (.comp (fixedL2Code p : PR 1) gs) b (.comp (.zero:PR 1) gs)).compile ts):=
    (satCodeCongr S (fixedL2Code p) (.comp (fixedL2Code p : PR 1) gs) b (.comp (.zero:PR 1) gs) ts
      (by intro M _ _ xs;simp [fixedL2Code,constE,Equations.comp])).mp s
  have ds:∀ i,D T Γ (graph (gs i) ts (us i)):=by
    intro i
    exact graphCompIntro .succ (fun _=>.proj 0) ts (fun _=>v) _ (fun _=>eqRefl _) (eqRefl _)
  exact (satInputCompose S (fixedL2Code p) a .zero gs ts us ds).mp s'

#print axioms codedInductionBase
#print axioms codedInductionStep
end L2Logic.CodedOmega.Literal.L2Transfer
