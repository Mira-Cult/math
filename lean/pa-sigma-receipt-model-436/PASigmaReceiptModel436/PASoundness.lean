import PASigmaReceiptModel436.ReceiptCompleteness
import PALogic.Soundness

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.WordIndex
open Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA.NumericSyntax.Model (fixedTermValue termValueM)
open PALogic.Spec.PA.NumericSyntax.Model.General
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

/-- Original PA formula interpreted by a fixed arithmetic relation over
one packed environment. This is not a uniform truth predicate. -/
def termRel (t:Term) : PR 1 := two termEvalPR (constant (termCode t)) (.proj 0)
def formRel : Form→Relation 1
  | .eq a b => eqF (termRel a) (termRel b)
  | .lt a b => ltF (termRel a) (termRel b)
  | .imp p q => .imp (formRel p) (formRel q)
  | .neg p => .neg (formRel p)
  | .all x p => .all (use1 (formRel p) (two (setPR x) (.proj 0) (.proj 1)))

theorem termRelExact (t:Term)(e:M) : at1 (termRel t) e=termValueM (packedEnv e) t := by
  unfold at1 termRel
  rw [twoE,constE,Equations.proj]
  exact fixedTermValue t e

theorem formRelExact (B:Nat→M→Prop)(p:Form)(e:M) : modelHolds B (formRel p) (fun _=>e)↔PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds (packedEnv e) p := by
  have vv (e:M) : (fun _:Fin 1=>e)=push e Fin.elim0 := by funext i;exact Fin.cases rfl (fun z=>z.elim0) i
  induction p generalizing e with
  | eq t u => rw [formRel,eqModel,vv];change at1 (termRel t) e=at1 (termRel u) e ↔ _;rw [termRelExact,termRelExact];rfl
  | lt t u => rw [formRel,ltModel,vv];change at1 (termRel t) e<ₚ at1 (termRel u) e ↔ _;rw [termRelExact,termRelExact];rfl
  | imp p q ih jh=> change (modelHolds B (formRel p) (fun _=>e)→modelHolds B (formRel q) (fun _=>e))↔_;exact imp_congr (ih e) (jh e)
  | neg p ih=>change (¬modelHolds B (formRel p) (fun _=>e))↔_;exact not_congr (ih e)
  | all x p ih=>
    change (∀ v,modelHolds B (use1 (formRel p) (two (setPR x) (.proj 0) (.proj 1))) (Fin.cases v (fun _=>e)))↔∀ v,PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds ((packedEnv e).update x v) p
    apply forall_congr' fun v=>?_
    rw [modelUse1,twoE,Equations.proj,Equations.proj]
    change modelHolds B (formRel p) (fun _=>at2 (setPR x) v e)↔_
    rw [setPRExact]
    have he:=ih (setM x v e)
    rw [updateEnvExact] at he
    exact he

theorem modelInduction (B:Nat→M→Prop)(ind:FullInduction B)(p:Form)(x:Nat)(e:M)
    (base:PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds ((packedEnv e).update x Z) p)
    (step:∀ i,PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds ((packedEnv e).update x i) p→PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds ((packedEnv e).update x (S i)) p) :
    ∀ i,PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds ((packedEnv e).update x i) p := by
  let r:=use1 (formRel p) (two (setPR x) (.proj (0:Fin 2)) (.proj 1))
  have eq (i:M) : modelHolds B r (Fin.cases i (fun _=>e))↔PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds ((packedEnv e).update x i) p := by
    change modelHolds B (use1 (formRel p) (two (setPR x) (.proj (0:Fin 2)) (.proj 1))) (Fin.cases i (fun _=>e))↔_
    rw [modelUse1,twoE,Equations.proj,Equations.proj]
    change modelHolds B (formRel p) (fun _=>at2 (setPR x) i e)↔_
    rw [setPRExact,formRelExact,updateEnvExact]
  intro i
  apply (eq i).mp
  apply ind r (fun _=>e)
  · exact (eq Z).mpr base
  · intro k h;exact (eq _).mpr (step k ((eq _).mp h))

theorem mulFirstZero (b:M) : at2 mulPR Z b=Z:=by unfold at2 mulPR;rw [Equations.recZ,Equations.zero]
theorem mulFirstSucc (a b:M) : at2 mulPR (S a) b=at2 mulPR a b⊕ₚ b := by unfold at2 mulPR;rw [Equations.recS,Aperture.PRA.addE,Equations.proj,Equations.proj];rfl

theorem mulSecondZero (a:M) : at2 mulPR a Z=Z := by
  apply Model.induction (fun a=>at2 mulPR a Z=Z) (by pra_matrix) (mulFirstZero _) _ a
  intro i ih;rw [mulFirstSucc,ih,addZ]
theorem mulSecondSucc (a b:M) : at2 mulPR a (S b)=at2 mulPR a b⊕ₚ a := by
  apply Model.induction (fun a=>at2 mulPR a (S b)=at2 mulPR a b⊕ₚ a) (by pra_matrix) _ _ a
  · rw [mulFirstZero,mulFirstZero,addZ]
  · intro i ih
    rw [mulFirstSucc,ih,mulFirstSucc,addS,addS,addAssoc,addAssoc,addComm i b]

theorem ltSuccModel (a b:M) : a<ₚ S b ↔ a<ₚ b∨a=b := by
  constructor
  · intro h;exact ltOrEq (lePred h)
  · rintro (h|rfl)
    · exact leTrans h (leStep _)
    · exact leR _

/-- Soundness of the original PA Hilbert proof in an arbitrary PRA model
with literal arithmetic induction. All original PA constructors, including
induction, are handled without a standard-model truth argument. -/
theorem paSoundM (B:Nat→M→Prop)(ind:FullInduction B){p:Form}(h:PALogic.Spec.PA.Derives p) :
    ∀ e:M,PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds (packedEnv e) p := by
  induction h with
  | mp _ _ ih jh=>exact fun e=>ih e (jh e)
  | gen x p ih=>intro e v;rw [←updateEnvExact];exact ih _
  | k1 _ _=>exact fun _ hp _=>hp
  | k2 _ _ _=>exact fun _ hpqr hpq hp=>hpqr hp (hpq hp)
  | k3 _ _=>exact fun _ hnqnp hp=>Classical.byContradiction fun hnq=>hnqnp hnq hp
  | allDist _ _ _=>exact fun _ hall hp v=>hall v (hp v)
  | allVacuous x p hx=>exact fun e hp v=>(holds_update_of_not_mem p x v hx (packedEnv e)).mpr hp
  | allElim x t p hs=>exact fun e hall=>(holds_subst p x t hs (packedEnv e)).mpr (hall (termValueM (packedEnv e) t))
  | eqRefl _=>exact fun _=>rfl
  | eqSubst x t u p ht hu=>
    intro e eq hpt
    have h1:=(holds_subst p x t ht (packedEnv e)).mp hpt
    change termValueM (packedEnv e) t=termValueM (packedEnv e) u at eq
    rw [eq] at h1
    exact (holds_subst p x u hu (packedEnv e)).mpr h1
  | pa1 t=>exact fun e=>Equations.nz (termValueM (packedEnv e) t)
  | pa2 t u=>exact fun e=>Equations.inj (termValueM (packedEnv e) t) (termValueM (packedEnv e) u)
  | pa3 t=>exact fun e=>addZ (termValueM (packedEnv e) t)
  | pa4 t u=>exact fun e=>addS (termValueM (packedEnv e) t) (termValueM (packedEnv e) u)
  | pa5 t=>exact fun e=>mulSecondZero (termValueM (packedEnv e) t)
  | pa6 t u=>exact fun e=>mulSecondSucc (termValueM (packedEnv e) t) (termValueM (packedEnv e) u)
  | ltZero t=>exact fun e=>noSuccZ (termValueM (packedEnv e) t)
  | ltSucc t u=>
    intro e
    let a:=termValueM (packedEnv e) t
    let b:=termValueM (packedEnv e) u
    change ¬((a<ₚ S b→(¬a<ₚ b→a=b))→¬((¬a<ₚ b→a=b)→a<ₚ S b))
    have iff := ltSuccModel a b
    exact fun z=>z (fun h hn=>(iff.mp h).resolve_left hn) (fun h=>iff.mpr (Classical.byContradiction fun e=>e (.inr (h (fun q=>e (.inl q))))))
  | ind x p h0 hs=>
    intro e hp0 hps v
    have hbase:PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds ((packedEnv e).update x Z) p:=(holds_subst p x .zero h0 (packedEnv e)).mp hp0
    have step (n:M)(hn:PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds ((packedEnv e).update x n) p):PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds ((packedEnv e).update x (S n)) p:=by
      have hsn:=(holds_subst p x (.succ (.var x)) hs ((packedEnv e).update x n)).mp (hps n hn)
      simp only [termValueM,PALogic.Spec.PA.NumericSyntax.Model.General.Env.update,ite_true] at hsn
      rwa [env_update_idem] at hsn
    exact modelInduction B ind p x e hbase step v
#print axioms paSoundM
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
