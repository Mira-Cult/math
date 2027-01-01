import OrdinalAnalysisAdaptersPAClockReflection436.DynamicEnvironmentPRA
import OrdinalAnalysisAdaptersPAModel436.SourceGroundingPrinter
import PASigmaReceiptModel436.TermFormulaModel
import OrdinalAnalysisAdaptersPAClockReflection436.PRGraphComplete
import OrdinalAnalysisAdaptersPAClockReflection436.SignedPrincipal
/-! Finite syntax-directed falsification plans for fixed original PA
formulas. Guards and choices are actual PR programs on packed valuation
codes. Only the existential side requires a universal local *guard
preservation proof*, not a truth decision for arbitrary quantified formulas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def bitNot {k:Nat}(p:PR k):PR k:=eqIf p (constant 1) .zero (constant 1)
def bitAnd {k:Nat}(p q:PR k):PR k:=eqIf p (constant 1) q .zero
def bitOr {k:Nat}(p q:PR k):PR k:=eqIf p (constant 1) (constant 1) q
def termPR (t:Term):PR 1:=two termEvalPR (constant (termCode t)) (.proj 0)
def val (t:Term)(e:M):M:=at1 (termPR t) e
def putPR {k:Nat} (x:Nat)(v e:PR k):PR k:=three dynamicSetPR (constant x) v e
-- The type parameter is implicit in all compositional constructors.
def put (x:Nat)(v e:M):M:=setDyn (lit x) v e
theorem termValue (t:Term)(e:M):val t e=termValueM (fun i=>at2 wordGetDPR (lit i) e) t := by
  unfold val termPR at1
  rw [twoE,constE,Equations.proj]
  exact fixedTermValue _ _
theorem putExact {k:Nat}(x:Nat)(v e:PR k)(a:Fin k→M):
    eval (putPR x v e) a=put x (eval v a) (eval e a) := by
  unfold putPR put
  rw [Aperture.PRA.Packed.Parametric.threeEActual,constE]
theorem notExact (p:PR 1)(e:M):at1 (bitNot p) e=O↔at1 p e≠O := by
  unfold bitNot at1;rw [eqIfE',constE,Equations.zero]
  change (if at1 p e=O then Z else (O:M))=O↔at1 p e≠O
  split <;> simp_all [show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]
theorem andExact (p q:PR 1)(e:M):at1 (bitAnd p q) e=O↔at1 p e=O∧at1 q e=O := by
  unfold bitAnd at1;rw [eqIfE',constE,Equations.zero]
  change (if at1 p e=O then at1 q e else Z)=O↔at1 p e=O∧at1 q e=O
  split <;> simp_all [show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]
theorem orExact (p q:PR 1)(e:M):at1 (bitOr p q) e=O↔at1 p e=O∨at1 q e=O := by
  unfold bitOr at1;rw [eqIfE',constE]
  change (if at1 p e=O then O else at1 q e)=O↔at1 p e=O∨at1 q e=O
  split <;> simp_all

def equalPR (t u:Term):PR 1:=eqIf (termPR t) (termPR u) (constant 1) .zero
def lowerPR (t u:Term):PR 1:=ltIf (termPR t) (termPR u) (constant 1) .zero
theorem equalExact (t u:Term)(e:M):at1 (equalPR t u) e=O↔val t e=val u e := by
  unfold equalPR at1;rw [eqIfE',constE,Equations.zero]
  change (if val t e=val u e then O else Z)=O↔_
  split <;> simp_all [show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]
theorem lowerExact (t u:Term)(e:M):at1 (lowerPR t u) e=O↔val t e<ₚval u e := by
  unfold lowerPR at1
  by_cases h:val t e<ₚval u e
  · rw [ltIfYes _ _ _ _ _ h,constE];simp [h];rfl
  · rw [ltIfNo _ _ _ _ _ ((leOrLt _ _).resolve_right h),Equations.zero]
    simp [h,show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]

/-- A signed fixed formula with a finite PR bad-state strategy.
positive=true means that the formula itself must be false.
Negative universal receives any witness from the source proof;
positive universal chooses a counterexample by a PR selector. -/
inductive Plan : Bool→Form→Type where
  | eqPos (t u:Term):Plan true (.eq t u)
  | eqNeg (t u:Term):Plan false (.eq t u)
  | ltPos (t u:Term):Plan true (.lt t u)
  | ltNeg (t u:Term):Plan false (.lt t u)
  | flip {s:Bool}{p:Form}:Plan (!s) p→Plan s (.neg p)
  | impPos {a b:Form}:Plan false a→Plan true b→Plan true (.imp a b)
  | impNeg {a b:Form}:Plan true a→Plan false b→Plan false (.imp a b)
  | allPos {x:Nat}{p:Form}: (choose:PR 1)→Plan true p→Plan true (.all x p)
  | allNeg {x:Nat}{p:Form}: (guard:PR 1)→Plan false p→Plan false (.all x p)

def Plan.guard : {s:Bool}→{p:Form}→Plan s p→PR 1
  | _,_,.eqPos t u=>bitNot (equalPR t u)
  | _,_,.eqNeg t u=>equalPR t u
  | _,_,.ltPos t u=>bitNot (lowerPR t u)
  | _,_,.ltNeg t u=>lowerPR t u
  | _,_,.flip P=>P.guard
  | _,_,.impPos P Q=>bitAnd P.guard Q.guard
  | _,_,.impNeg P Q=>bitOr P.guard Q.guard
  | _,_,.allPos (x:=x) v P=>one P.guard (putPR x v (.proj 0))
  | _,_,.allNeg g _=>g

def Bad {s:Bool}{p:Form}(P:Plan s p)(e:M):Prop:=at1 P.guard e=O
def Plan.Correct : {s:Bool}→{p:Form}→Plan s p→Prop
  | _,_,.eqPos _ _=>True
  | _,_,.eqNeg _ _=>True
  | _,_,.ltPos _ _=>True
  | _,_,.ltNeg _ _=>True
  | _,_,.flip P=>P.Correct
  | _,_,.impPos P Q=>P.Correct∧Q.Correct
  | _,_,.impNeg P Q=>P.Correct∧Q.Correct
  | _,_,.allPos _ P=>P.Correct
  | _,_,.allNeg (x:=x) g P=>P.Correct∧∀ (M:Type) [Ops M] [Model M] (e i:M),at1 g e=O→Bad P (put x i e)
theorem eqPosBad (t u:Term)(e:M):Bad (.eqPos t u) e↔val t e≠val u e:=by
  unfold Bad Plan.guard;rw [notExact];exact not_congr (equalExact _ _ _)
theorem eqNegBad (t u:Term)(e:M):Bad (.eqNeg t u) e↔val t e=val u e:=equalExact _ _ _
theorem ltPosBad (t u:Term)(e:M):Bad (.ltPos t u) e↔¬val t e<ₚval u e:=by
  unfold Bad Plan.guard;rw [notExact];exact not_congr (lowerExact _ _ _)
theorem ltNegBad (t u:Term)(e:M):Bad (.ltNeg t u) e↔val t e<ₚval u e:=lowerExact _ _ _
theorem impPosBad {a b:Form}(P:Plan false a)(Q:Plan true b)(e:M):Bad (.impPos P Q) e↔Bad P e∧Bad Q e:=andExact _ _ _
theorem impNegBad {a b:Form}(P:Plan true a)(Q:Plan false b)(e:M):Bad (.impNeg P Q) e↔Bad P e∨Bad Q e:=orExact _ _ _
theorem allPosBad {x:Nat}{p:Form}(v:PR 1)(P:Plan true p)(e:M):Bad (.allPos (x:=x) v P) e↔Bad P (put x (at1 v e) e) := by
  change at1 (one P.guard (putPR x v (.proj 0))) e=O↔at1 P.guard (put x (at1 v e) e)=O
  have h:at1 (one P.guard (putPR x v (.proj 0))) e=at1 P.guard (put x (at1 v e) e):=by
    unfold at1;rw [oneE,putExact,Equations.proj];rfl
  rw [h]
def andPlan {a b:Form}(P:Plan true a)(Q:Plan true b):Plan true (.and a b):=
  .flip (.impNeg P (.flip Q))
theorem andBad {a b:Form}(P:Plan true a)(Q:Plan true b)(e:M):
    Bad (andPlan P Q) e↔Bad P e∨Bad Q e:=orExact _ _ _
def exPlan {x:Nat}{p:Form}(g:PR 1)(P:Plan true p):Plan true (.ex x p):=
  .flip (.allNeg g (.flip P))
theorem exBad {x:Nat}{p:Form}(g:PR 1)(P:Plan true p)(e:M):
    Bad (exPlan (x:=x) g P) e↔at1 g e=O:=Iff.rfl
theorem andCorrect {a b:Form}{P:Plan true a}{Q:Plan true b}(h:P.Correct)(k:Q.Correct):(andPlan P Q).Correct:=⟨h,k⟩
theorem exCorrect {x:Nat}{p:Form}(g:PR 1)(P:Plan true p)(h:P.Correct)
    (step:∀ (M:Type) [Ops M] [Model M] (e i:M),at1 g e=O→Bad P (put x i e)):
    (exPlan (x:=x) g P).Correct:=⟨h,step⟩
def bAllPlan {x:Nat}{p:Form}(t:Term)(v:PR 1)(P:Plan true p):Plan true (.bAll x t p):=
  .allPos v (.impPos (.ltNeg (.var x) t) P)
theorem bAllBad {x:Nat}{p:Form}(t:Term)(v:PR 1)(P:Plan true p)(e:M):
    Bad (bAllPlan (x:=x) t v P) e↔
      val (.var x) (put x (at1 v e) e)<ₚval t (put x (at1 v e) e)∧Bad P (put x (at1 v e) e):=by
  change Bad (.allPos (x:=x) v (.impPos (.ltNeg (.var x) t) P)) e↔_
  exact (allPosBad v _ e).trans ((impPosBad _ _ _).trans (and_congr (ltNegBad _ _ _) Iff.rfl))
def bExPlan {x:Nat}{p:Form}(t:Term)(g:PR 1)(P:Plan true p):Plan true (.bEx x t p):=
  exPlan g (andPlan (.ltPos (.var x) t) P)
theorem bExCorrect {x:Nat}{p:Form}(t:Term)(g:PR 1)(P:Plan true p)(h:P.Correct)
    (step:∀ (M:Type) [Ops M] [Model M] (e i:M),at1 g e=O→
      (¬val (.var x) (put x i e)<ₚval t (put x i e))∨Bad P (put x i e)):
    (bExPlan (x:=x) t g P).Correct:=by
  apply exCorrect;exact andCorrect trivial h
  intro M _ _ e i h
  rw [andBad,ltPosBad];exact step M e i h

#print axioms bAllBad
#print axioms bExCorrect
end PALogic.Spec.PA.Signed.FalsePlan
