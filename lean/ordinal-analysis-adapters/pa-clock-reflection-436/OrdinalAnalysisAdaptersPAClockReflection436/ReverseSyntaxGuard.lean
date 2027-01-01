import OrdinalAnalysisAdaptersPAClockReflection436.ReverseFreeGuard
import OrdinalAnalysisAdaptersPAClockReflection436.SyntaxReceiptConstructors
import OrdinalAnalysisAdaptersPAModel436.PASubstitutionValidModel

/-! Primitive-recursive syntax-only receipts for a fixed original Sigma1
body with a model-valued numeral substitution. No truth receipt is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace OrdinalAnalysis.PAReflection.Reverse
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open PALogic.Spec.PA PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.Spec.PA.SigmaWitness
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable

def termProgram (x:Nat)(t:Term) : PR 1 :=
  two termSubPR (constant (termCode t)) (pair (constant x) (one numeralRaw (.proj 0)))
def atomProgram (x:Nat)(l n:Bool)(t u:Term) : PR 1 :=
  makeNode (constant (atomTag l n)) .zero (atomRaw l n (termProgram x t) (termProgram x u)) .zero
    (pair (termProgram x t) (termProgram x u))
def binProgram (d:Bool)(a b:PR 1) : PR 1 :=
  makeNode (constant (if d then 5 else 4)) .zero (binRaw d (one (form I) a) (one (form I) b)) .zero (pair a b)
def exProgram (x:Nat)(a:PR 1): PR 1 :=
  makeNode (constant 6) .zero
    (pair (constant 4) (pair (constant 5) (pair (constant x) (pair (constant 4) (one (form I) a))))) .zero
    (pair (constant x) (pair .zero a))
def allProgram (x:Nat)(b a:PR 1): PR 1 :=
  makeNode (constant 7) .zero (allRaw (constant x) b (one (form I) a)) .zero
    (pair (constant x) (pair b (pair a .zero)))
def syntaxProgram (x:Nat) : Body→PR 1
  | .eq t u=>atomProgram x false false t u
  | .lt t u=>atomProgram x true false t u
  | .negEq t u=>atomProgram x false true t u
  | .negLt t u=>atomProgram x true true t u
  | .and p q=>binProgram false (syntaxProgram x p) (syntaxProgram x q)
  | .or p q=>binProgram true (syntaxProgram x p) (syntaxProgram x q)
  | .ex y p=>exProgram y (syntaxProgram x p)
  | .bAll y b p _=>allProgram y (termProgram x b) (syntaxProgram x p)

variable {M:Type} [Ops M] [Model M]
theorem termProgramExact (x:Nat)(t:Term)(n:M): at1 (termProgram x t) n=termSubM x n t := by
  unfold termProgram at1
  rw [twoE,constE,pairE,constE,oneE,Equations.proj]
  rfl
theorem termProgramPositive (x:Nat)(t:Term)(n:M) : Z<ₚ at1 termHeightPR (termSubM x n t) := by
  have hh := heightPositive (M:=M) t
  have ne := termSubHeight (lit x) (at1 numeralRaw n) (by rw [numeralHeight];exact Equations.nz _) (lit (termCode t)) (fun h=>notLT _ (h ▸ hh))
  rcases ltOrEq (leZ (at1 termHeightPR (termSubM x n t))) with lt|eq
  · exact lt
  · exact False.elim (ne eq.symm)
theorem atomProgramExact (x:Nat)(l m:Bool)(t u:Term)(n:M):
    at1 (atomProgram x l m t u) n=syntaxAtomM l m (termSubM x n t) (termSubM x n u) Z := by
  cases l <;> cases m <;>
    simp only [atomProgram,atomRaw,makeNode,at1,pairE,constE,Equations.zero,syntaxAtomM,nodeM,atomRawM,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false]
  all_goals simp only [←termProgramExact,at1]
theorem binProgramExact (d:Bool)(a b:PR 1)(n:M):
    at1 (binProgram d a b) n=syntaxBinM d Z (at1 a n) (at1 b n) := by
  cases d <;> simp only [binProgram,binRaw,makeNode,at1,pairE,constE,Equations.zero,oneE,syntaxBinM,nodeM,binRawM,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false]
theorem exProgramExact (x:Nat)(a:PR 1)(n:M): at1 (exProgram x a) n=syntaxExM (lit x) Z Z (at1 a n) := by
  simp only [exProgram,makeNode,at1,pairE,constE,Equations.zero,oneE,syntaxExM,nodeM]
theorem allProgramExact (x:Nat)(b a:PR 1)(n:M): at1 (allProgram x b a) n=syntaxAllM (lit x) (at1 b n) (at1 a n) Z Z := by
  simp only [allProgram,makeNode,allRaw,at1,pairE,constE,Equations.zero,oneE,syntaxAllM,nodeM,allRawM]

/-- Both the original receipt checker and its original raw formula field. -/
theorem syntaxProgramCorrect (x:Nat)(p:Body)(n:M) (hb:NoBinder x p):
    let r:=at1 (syntaxProgram x p) n
    acceptedM r ∧ at1 (mode I) r=Z ∧ at1 (form I) r=bodySubM x n p ∧ at1 (env I) r=Z := by
  induction p with
  | eq t u | lt t u | negEq t u | negLt t u =>
    simp only [syntaxProgram,atomProgramExact]
    refine ⟨admitAtomSyntax _ _ _ _ _ (termProgramPositive x t n) (termProgramPositive x u n),?_,?_,?_⟩
    all_goals simp only [syntaxAtomM,nodeMode,nodeForm,nodeEnv,atomRawM,bodySubM,atomCodeM,atomM,negM,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false]
  | and p q ih jh | or p q ih jh =>
    rcases ih hb.1 with ⟨ha,_,hf,_⟩
    rcases jh hb.2 with ⟨ka,_,kf,_⟩
    simp only [syntaxProgram,binProgramExact]
    refine ⟨admitBinSyntax _ _ _ _ ha ka,?_,?_,?_⟩
    all_goals simp only [syntaxBinM,nodeMode,nodeForm,nodeEnv,binRawM,bodySubM,PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model.andM,PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model.orM,impM,negM,hf,kf,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false]
  | ex y p ih =>
    rcases ih hb.2 with ⟨ha,_,hf,_⟩
    simp only [syntaxProgram,exProgramExact]
    refine ⟨admitExSyntax _ _ _ _ ha,?_,?_,?_⟩
    all_goals simp only [syntaxExM,nodeMode,nodeForm,nodeEnv,bodySubM,exM,negM,allM,hf]
  | bAll y b p fresh ih =>
    rcases ih hb.2 with ⟨ha,_,hf,_⟩
    simp only [syntaxProgram,allProgramExact,termProgramExact]
    have vr : at2 varPR (termSubM x n b) (lit y)=Z := termSubAbsent x n (lit y) b
      (fun v hv _ eq => fresh (litInjective _ _ eq ▸ hv))
    refine ⟨admitAllSyntax _ _ _ _ _ (termProgramPositive x b n) vr ha,?_,?_,?_⟩
    all_goals simp only [syntaxAllM,nodeMode,nodeForm,nodeEnv,bodySubM,boundedM,allRawM,allM,impM,atomM,hf]

#print axioms syntaxProgramCorrect
theorem formGuardModel (b:Body)(hb:b.form=graphTemplateB)(hn:NoBinder 2 b)(n:M):
    at3 syntaxPR (at1 bodyProgramB n) Z (at1 (syntaxProgram 2 b) n)=O := by
  have h:=syntaxProgramCorrect 2 b n hn
  apply (syntaxDynamicExact ..).mpr
  rw [bodyProgramExactB b hb hn,sndPair]
  refine ⟨?_,h.2.1,h.2.2.1,h.2.2.2,h.1⟩
  change VForm (canonFN (bodySubM 2 n b))
  rw [canonFValid,←bodySubExact 2 n b hn]
  apply formSubHeight _ _ (by rw [numeralHeight];exact Equations.nz _)
  have h := evalStandard (M:=M) formHeightPR (fun _=>formCode b.form)
  have eq:(fun _:Fin 1=>(lit (formCode b.form):M))=push (lit (formCode b.form)) Fin.elim0 := by funext i;exact Fin.cases rfl (fun j=>j.elim0) i
  rw [eq] at h
  change at1 formHeightPR (lit (formCode b.form))=lit (unary formHeightPR (formCode b.form)) at h
  rw [formHeightExact] at h
  rw [h]
  intro bad
  have zz:=litInjective _ 0 bad
  have hp : ∀ p:Form, formHeight p≠0 := by intro p;cases p <;> simp [formHeight]
  exact hp _ zz

open Aperture.PRA.Object in
theorem formGuardDerives (b:Body)(hb:b.form=graphTemplateB)(hn:NoBinder 2 b):
    Object.Derives plain [] (.eq (.three syntaxPR (.one bodyProgramB (.var 0)) .zero (.one (syntaxProgram 2 b) (.var 0))) (.succ .zero)) := by
  apply Object.complete
  intro M _ _ _ ν _
  simp only [Fm.holds,Tm.valThree,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val]
  exact formGuardModel b hb hn (ν 0)

open Aperture.PRA.Object in
theorem freeGuardDerives : Object.Derives plain [] (.eq (.one (one freeOnlyPR (one second (.proj 0))) (.one bodyProgramB (.var 0))) (.succ .zero)) := by
  apply Object.complete
  intro M _ _ _ ν _
  simp only [Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val]
  exact freeGuardModel (ν 0)
#print axioms formGuardDerives
#print axioms freeGuardDerives
end OrdinalAnalysis.PAReflection.Reverse
