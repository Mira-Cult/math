import L2LogicMathlib436.LiteralProofChecker
import PALogic.PRNumeralProof
import OrdinalAnalysisAdaptersGoodsteinMathlib436.ConditionalIncompleteness

/-! Exact encoded provability predicate for the original singleton-extra
ACA0 certificate checker. Numeralwise proof necessitation and the
contradiction-code identification are proved; internal HBL conditions
and diagonalization remain separate obligations. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 L2Logic.CodedOmega L2Logic.CodedOmega.Literal
open L2Logic.ACA0 L2Logic.ACA0.Certificate
open PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code

def singletonTheory (e:L2.Form) : L2.Form→Prop := fun p=>p=e

def literalCheckerFor (e a:L2.Form) : PR 1 :=
  .comp checkRawLiteral (Fin.cases (constant (formCode e))
    (Fin.cases (.proj 0) (fun _=>constant (formCode a))))

theorem checkerForExact (e a:L2.Form)(n:Nat):
    unary (literalCheckerFor e a) n=bit (Certificate.checkNat (fun q=>decide (q=e)) n a):=by
  unfold literalCheckerFor unary
  rw [PR.eval.eq_4]
  have eq:(fun i=>(Fin.cases (constant (formCode e)) (Fin.cases (.proj 0) (fun _=>constant (formCode a))) i : PR 1).eval (cons n Fin.elim0))=
      cons (formCode e) (cons n (cons (formCode a) Fin.elim0)):=by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases rfl (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j) i
    · exact runConstant _ _
    · exact runConstant _ _
  rw [eq]
  exact checkRawLiteralCertificate e a n

def concreteBox (e a:L2.Form) : L2.Form :=
  .ex0 4 (conditionalAccepted (literalCheckerFor e a) (.var 4))

private theorem closedSafe (x:Nat)(t:Term)(h:t.vars=[])(A:L2.Form):SafeSubst0 x t A:=by
  induction A with
  | eq _ _=>trivial
  | lt _ _=>trivial
  | mem _ _=>trivial
  | imp _ _ ih jh=>exact ⟨ih,jh⟩
  | neg _ ih=>exact ih
  | all1 _ _ ih=>exact ih
  | all0 y _ ih=>
    by_cases e:y=x
    · exact Or.inl e
    · exact Or.inr ⟨by simp [h],ih⟩

theorem concreteNecessitate (e a:L2.Form)(d:D (singletonTheory e) [] a):
    D (singletonTheory e) [] (concreteBox e a):=by
  have et:∀ p,decide (p=e)=true↔singletonTheory e p:=by intro p;simp [singletonTheory]
  obtain ⟨c,ok⟩:=Certificate.acceptsComplete et d
  let n:=Certificate.encode c
  have chk:Certificate.checkNat (fun p=>decide (p=e)) n a=true:=
    (Certificate.checkNatExact et n a).mpr ⟨c,rfl,ok⟩
  let p:=literalCheckerFor e a
  have value:unary p n=1:=by rw [checkerForExact,chk];rfl
  have h:=numeralDerives p (fun _=>n)
  have ee:p.eval (fun _=>n)=unary p n:=by
    unfold unary
    congr 1
    funext i;exact Fin.cases rfl (fun z=>Fin.elim0 z) i
  rw [ee,value] at h
  have dg:D (singletonTheory e) [] (graph p (fun _=>.num n) (.num 1)):=liftPA h
  let A:=conditionalAccepted p (.var 4)
  have safe:=closedSafe 4 (.num n) (PALogic.PATrace.vars_num _) A
  have q:=graphSubstDerives (T:=singletonTheory e) (Γ:=[]) p (fun _=>.var 4) (.num 1) 4 (.num n) safe
  have inst:D (singletonTheory e) [] (A.subst0 4 (.num n)):=by
    apply q.mpr
    exact dg
  exact ex0Intro safe inst

theorem concreteBoxBotExact (e:L2.Form):
    concreteBox e L2.Form.bot = .neg (noAcceptedCode (literalCheckerFor e L2.Form.bot)):=rfl

theorem concreteCheckerIdentifiesBot (e:L2.Form):
    D (singletonTheory e) [] (.imp (concreteBox e L2.Form.bot)
      (.neg (noAcceptedCode (literalCheckerFor e L2.Form.bot)))):=by
  rw [concreteBoxBotExact]
  apply introImp
  exact hyp (by simp)

theorem concreteRightCutUnprovable (e:L2.Form)(dom:PR 1)(r:PR 2)(a:Nat)
    (dist:∀ p q,D (singletonTheory e) [] (.imp (concreteBox e (.imp p q))
      (.imp (concreteBox e p) (concreteBox e q))))
    (intro:∀ p,D (singletonTheory e) [] (.imp (concreteBox e p) (concreteBox e (concreteBox e p))))
    (diag:∃ G,D (singletonTheory e) [] (.imp G (.imp (concreteBox e G) L2.Form.bot)) ∧
      D (singletonTheory e) [] (.imp (.imp (concreteBox e G) L2.Form.bot) G))
    (consistent:¬D (singletonTheory e) [] L2.Form.bot):
    ¬D (singletonTheory e) [] (rightCutAt (literalCheckerFor e L2.Form.bot) dom r a):=
  taggedRightCutUnprovable _ _ _ _ (concreteBox e)
    ⟨concreteNecessitate e,dist,intro,diag⟩ consistent (concreteCheckerIdentifiesBot e)

#print axioms concreteRightCutUnprovable
#print axioms checkerForExact
#print axioms concreteNecessitate
#print axioms concreteCheckerIdentifiesBot
end L2Logic.ACA0.Context
