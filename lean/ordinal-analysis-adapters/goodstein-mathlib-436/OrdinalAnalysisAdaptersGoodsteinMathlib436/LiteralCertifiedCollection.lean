import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralCertifiedPoint
import PRAL2BridgeMathlib436.LiteralFiniteWitnessCollection

/-! Literal acceptance and finite collection of evaluator witnesses
for all raw certificate pairs in the coded omega-model extension. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic Aperture.PRA.Packed.Parametric
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}
attribute [local instance] Classical.propDecidable

theorem acceptedPoint {R S : Nat} (h:ModelClauses T Γ R S) (extra:PALogic.Spec.PA.Form) (d:PR 3)
    (et:ExtraTruth T Γ S (.num (formCode (extraFormula extra)))) (q:Term) (X:Nat)
    (ok:D T Γ (graph (verifyPair extra d) (fun _=>q) (.num 1))) :
    D T Γ ((Relation.existsR (witnessBody (guardedPoint extra d))).compile (terms2 q (.var X))) := by
  let ts:Fin 1→Term:=fun _=>q
  let goal:=(Relation.existsR (witnessBody (guardedPoint extra d))).compile (terms2 q (.var X))
  apply withGraphValue first ts goal [X]
  intro E hE de
  let Δ:=Γ++[graph first ts (.var E)]
  have ext:∀ p∈Γ,p∈Δ:=fun p hp=>List.mem_append_left _ hp
  apply withGraphValue second ts goal [X,E]
  intro N _ dn
  let Θ:=Δ++[graph second ts (.var N)]
  have ext1:∀ p∈Δ,p∈Θ:=fun p hp=>List.mem_append_left _ hp
  let ys:=terms2 (.var E) (.var N)
  let gs:Fin 2→PR 1:=Fin.cases first (fun _=>second)
  have ds:∀ i,D T Θ (graph (gs i) ts (ys i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Θ (graph (gs i) ts (ys i))) (weaken de ext1)
      (fun j=>Fin.cases dn (fun z=>Fin.elim0 z) j) i
  have check:D T Θ (graph (sourceVerifierLiteral extra d) ys (.num 1)):=
    (graphCompValues (sourceVerifierLiteral extra d) gs ts ys (.num 1) ds).mp (weaken (weaken ok ext) ext1)
  have XE:X≠E:=fun ee=>hE (by simp [ee])
  let K:=freshVar [X,E]
  have hk:K∉[X,E]:=freshVar_not_mem _
  have KX:K≠X:=fun ee=>hk (by simp [ee])
  have KE:K≠E:=fun ee=>hk (by simp [ee])
  have et':ExtraTruth T Θ S (.num (formCode (extraFormula extra))) :=fun a b=>weaken (weaken (et a b) ext) ext1
  have total:=sourceVerifierReflection (ModelClauses.weaken' h (fun p hp=>ext1 p (ext p hp))) extra d
    (.var E) (.var N) et' X K (by simp [PALogic.Spec.PA.Term.vars,XE]) (by simp [PALogic.Spec.PA.Term.vars,KE]) (Ne.symm KX) check
  have veq:v3 (.var E) (.var X) (.var K)=terms3 (.var E) (.var X) (.var K):=by
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j) i
  unfold ambientTotality at total
  rw [veq] at total
  have ex:D T Θ (.ex0 K (graph d (terms3 (.var E) (.var X) (.var K)) (.num 1))):=all0Self total
  apply withExistsFreshShadow ex [X,E,K]
  intro k _ _ _ safe
  let P:=graph d (terms3 (.var E) (.var X) (.var K)) (.num 1)
  let Φ:=Θ++[P.subst0 K (.var k)]
  have ext2:∀ p∈Θ,p∈Φ:=fun p hp=>List.mem_append_left _ hp
  have dk:D T Φ (graph d (terms3 (.var E) (.var X) (.var k)) (.num 1)) := by
    have r:=(graphSubstDerives (T:=T) (Γ:=Φ) d (terms3 (.var E) (.var X) (.var K)) (.num 1) K (.var k)
      (safeVarOfNoBind K k P safe)).mp (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
    have ve:(fun i=>(terms3 (.var E) (.var X) (.var K) i).subst K (.var k))=terms3 (.var E) (.var X) (.var k):=by
      funext i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>Fin.elim0 z) l) j) i
      · change (Term.var E).subst K (.var k)=.var E
        simp [PALogic.Spec.PA.Term.subst,Ne.symm KE]
      · change (Term.var X).subst K (.var k)=.var X
        simp [PALogic.Spec.PA.Term.subst,Ne.symm KX]
      · change (Term.var K).subst K (.var k)=.var k
        simp [PALogic.Spec.PA.Term.subst]
    rw [ve] at r
    exact r
  let zs:=terms3 q (.var X) (.var k)
  let vs:=terms3 (.var E) (.var X) (.var k)
  have hE':D T Φ (graph (one first (.proj 0)) zs (.var E)):=
    (graphCompValues first (fun _=>.proj 0) zs ts (.var E) (fun _=>eqRefl _)).mpr (weaken (weaken de ext1) ext2)
  let args:Fin 3→PR 3:=Fin.cases (one first (.proj 0)) (Fin.cases (.proj 1) (fun _=>.proj 2))
  have dd:∀ i,D T Φ (graph (args i) zs (vs i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Φ (graph (args i) zs (vs i))) hE'
      (fun j=>Fin.cases (eqRefl (.var X)) (fun l=>Fin.cases (eqRefl (.var k)) (fun z=>Fin.elim0 z) l) j) i
  have ev:D T Φ (graph (evaluatePair d) zs (.num 1)):=
    (graphCompValues d args zs vs (.num 1) dd).mpr dk
  have good:D T Φ (graph (guardedPoint extra d) zs (.num 1)):=by
    apply graphFromModelPredicateImp (evaluatePair d) (guardedPoint extra d) ?_ zs ev
    intro M _ _ xs ok'
    rw [guardedPoint,eqIfE',constE]
    change (if eval (one (verifyPair extra d) (.proj 0)) xs=O then eval (evaluatePair d) xs else O)=O
    rw [ok',ite_self]
  exact Relation.existsCompileIntro (witnessBody (guardedPoint extra d)) (terms2 q (.var X)) (.var k)
    ((witnessBodyRead (guardedPoint extra d) (.var k) q (.var X)).mpr good)

#print axioms acceptedPoint

theorem pointTotal {R S : Nat} (h:ModelClauses T Γ R S) (extra:PALogic.Spec.PA.Form) (d:PR 3)
    (et:ExtraTruth T Γ S (.num (formCode (extraFormula extra)))) (q:Term) (X:Nat) :
    D T Γ ((Relation.existsR (witnessBody (guardedPoint extra d))).compile (terms2 q (.var X))) := by
  let ts:Fin 1→Term:=fun _=>q
  let f:=verifyPair extra d
  let c:=constant (n:=1) 1
  let goal:=(Relation.existsR (witnessBody (guardedPoint extra d))).compile (terms2 q (.var X))
  apply graphFiniteCaseSplit c [eqFlag f c,ltFlag f c,ltFlag c f] (fun _ _ _ xs _=>compareFlags f c xs) ts
    (constGraph 1 ts) goal
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · let Δ:=Γ++[graph (eqFlag f c) ts (.num 1)]
    have E:∀ p∈Γ,p∈Δ:=fun p hp=>List.mem_append_left _ hp
    have ok:D T Δ (graph f ts (.num 1)):=by
      apply graphFromModelPredicateImp (eqFlag f c) f ?_ ts (hyp (by simp [Δ]))
      intro M _ _ xs h
      have e:=(eqFlagIff _ _ _).mp h
      change eval f xs=eval (constant 1) xs at e
      rw [constE] at e
      exact e
    exact acceptedPoint (ModelClauses.weaken' h E) extra d (fun a b=>weaken (et a b) E) q X ok
  · let Δ:=Γ++[graph (ltFlag f c) ts (.num 1)]
    have ok:D T Δ (graph (guardedPoint extra d) (terms3 q (.var X) .zero) (.num 1)):=
      rejectedPoint extra d q (.var X) true (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
    exact Relation.existsCompileIntro (witnessBody (guardedPoint extra d)) (terms2 q (.var X)) .zero
      ((witnessBodyRead (guardedPoint extra d) .zero q (.var X)).mpr ok)
  · let Δ:=Γ++[graph (ltFlag c f) ts (.num 1)]
    have ok:D T Δ (graph (guardedPoint extra d) (terms3 q (.var X) .zero) (.num 1)):=
      rejectedPoint extra d q (.var X) false (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
    exact Relation.existsCompileIntro (witnessBody (guardedPoint extra d)) (terms2 q (.var X)) .zero
      ((witnessBodyRead (guardedPoint extra d) .zero q (.var X)).mpr ok)

theorem certifiedCollection {R S : Nat} (h:ModelClauses T Γ R S) (extra:PALogic.Spec.PA.Form) (d:PR 3)
    (et:ExtraTruth T Γ S (.num (formCode (extraFormula extra)))) (X:Nat) :
    D T Γ ((Relation.all (Relation.existsR (collectionBody (guardedPoint extra d)))).compile (fun _=>.var X)) := by
  apply collectFiniteWitnesses
  apply Relation.allCompileIntroFresh (Relation.existsR (witnessBody (guardedPoint extra d))) (fun _=>.var X) []
  intro i _ _ _
  exact pointTotal h extra d et (.var i) X

#print axioms acceptedPoint
#print axioms pointTotal
#print axioms certifiedCollection
end OrdinalProperties.Goodstein.Coded
