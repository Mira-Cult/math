import PASigmaReceiptModel436.ReceiptDynamicShape
import OrdinalAnalysisAdaptersPAModel436.PASafeNumeralsModel

/-! Exact model truth extraction for an externally fixed Sigma1 body
whose distinguished free variable is replaced by a possibly
nonstandard numeral. The formula tree is genuinely dynamic. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.WordIndex
open Aperture.Code Aperture.Bridge SigmaWitness
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.Model.General
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

/-- A fixed body with no binder at the nominated substitution index. -/
def NoBinder (x : Nat) : Body→Prop
  | .eq .. | .lt .. | .negEq .. | .negLt .. => True
  | .and p q | .or p q => NoBinder x p ∧ NoBinder x q
  | .ex y p | .bAll y _ p _ => y≠x ∧ NoBinder x p

def termSubM (x : Nat) (n : M) (t : Term) : M :=
  at2 termSubPR (lit (termCode t)) (pairN (lit x) (at1 numeralRaw n))

theorem numeralValue (n e : M) : at2 termEvalPR (at1 numeralRaw n) e=n := by
  apply Model.induction (fun n=>at2 termEvalPR (at1 numeralRaw n) e=n) (by pra_matrix)
  · rw [numeralRawZero,evalZero]
  · intro i ih;rw [numeralRawSucc,evalSucc,ih]

theorem termSubValue (x : Nat) (n e : M) (t : Term) :
    at2 termEvalPR (termSubM x n t) e=termValueM ((packedEnv e).update x n) t := by
  induction t with
  | var y =>
    rw [termSubM,termCode,literalPair,show (lit 0:M)=Z from rfl,subVar]
    by_cases hy : x=y
    · subst y;rw [ite_eq_left rfl,numeralValue];simp [termValueM,General.Env.update]
    · have hn : (lit x:M)≠lit y := fun h=>hy (litInjective _ _ h)
      rw [ite_eq_right hn,evalVar]
      simp [termValueM,General.Env.update,packedEnv,Ne.symm hy]
  | zero=>rw [termSubM,termCode,literalPair,show (lit 0:M)=Z from rfl,PALogic.Spec.PA.NumericSyntax.Model.subZero,evalZero];rfl
  | succ t ih=>
    rw [termSubM,termCode,literalPair,subSucc,evalSucc]
    change S (at2 termEvalPR (termSubM x n t) e)=_
    rw [ih];rfl
  | add a b ih jh=>
    rw [termSubM,termCode,literalPair,literalPair,subBinary 3 _ _ _ (.inl rfl),evalAdd]
    change at2 termEvalPR (termSubM x n a) e ⊕ₚ at2 termEvalPR (termSubM x n b) e=_
    rw [ih,jh];rfl
  | mul a b ih jh=>
    rw [termSubM,termCode,literalPair,literalPair,subBinary 4 _ _ _ (.inr rfl),evalMul]
    change at2 mulPR (at2 termEvalPR (termSubM x n a) e) (at2 termEvalPR (termSubM x n b) e)=_
    rw [ih,jh];rfl

def bodySubM (x : Nat) (n : M) : Body→M
  | .eq t u=>atomCodeM false false (termSubM x n t) (termSubM x n u)
  | .lt t u=>atomCodeM true false (termSubM x n t) (termSubM x n u)
  | .negEq t u=>atomCodeM false true (termSubM x n t) (termSubM x n u)
  | .negLt t u=>atomCodeM true true (termSubM x n t) (termSubM x n u)
  | .and p q=>andM (bodySubM x n p) (bodySubM x n q)
  | .or p q=>orM (bodySubM x n p) (bodySubM x n q)
  | .ex y p=>exM (lit y) (bodySubM x n p)
  | .bAll y b p _=>boundedM (lit y) (termSubM x n b) (bodySubM x n p)

/-- The recursive shape is exactly the original numerical substitution
program applied to the original raw formula, not a separately selected
source formula. -/
theorem bodySubExact (x : Nat) (n : M) (p : Body) (h : NoBinder x p) :
    at2 formSubPR (lit (formCode p.form)) (pairN (lit x) (at1 numeralRaw n))=bodySubM x n p := by
  induction p with
  | eq t u=>rw [Body.form,formCode,literalPair,literalPair,subAtom 0 _ _ _ (.inl rfl)];rfl
  | lt t u=>rw [Body.form,formCode,literalPair,literalPair,subAtom 1 _ _ _ (.inr rfl)];rfl
  | negEq t u=>rw [Body.form,formCode,literalPair,formCode,literalPair,literalPair,subNeg,subAtom 0 _ _ _ (.inl rfl)];rfl
  | negLt t u=>rw [Body.form,formCode,literalPair,formCode,literalPair,literalPair,subNeg,subAtom 1 _ _ _ (.inr rfl)];rfl
  | and p q ih jh=>
    rw [Body.form,Form.and,formCode,literalPair,formCode,literalPair,literalPair,subNeg,subImp,formCode,literalPair,subNeg,ih h.1,jh h.2];rfl
  | or p q ih jh=>
    rw [Body.form,Form.or,formCode,literalPair,literalPair,subImp,formCode,literalPair,subNeg,ih h.1,jh h.2];rfl
  | ex y p ih=>
    have ne : (lit x:M)≠lit y := fun he=>h.1 (litInjective _ _ he).symm
    rw [Body.form,Form.ex,formCode,literalPair,formCode,literalPair,literalPair,subNeg,subAll,ite_eq_right ne,formCode,literalPair,subNeg,ih h.2];rfl
  | bAll y b p fresh ih=>
    have ne : (lit x:M)≠lit y := fun he=>h.1 (litInjective _ _ he).symm
    rw [Body.form,Form.bAll,formCode,literalPair,literalPair,subAll,ite_eq_right ne,formCode,literalPair,literalPair,subImp,
      formCode,literalPair,literalPair,subAtom 1 _ _ _ (.inr rfl),ih h.2,termCode,literalPair,show (lit 0:M)=Z from rfl,subVar,ite_eq_right ne]
    rfl

private theorem envRelUpdate' (x : Nat) (v e f : M) (h : envRel (lit x) v e f) :
    packedEnv f=(packedEnv e).update x v := by
  funext i
  unfold packedEnv General.Env.update
  rw [h (lit i)]
  by_cases hi:i=x
  · subst i;rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right (fun he=>hi (litInjective _ _ he)),ite_eq_right hi]

/-- Dynamic-numeral truth-mode receipt implies the original body in the
updated numerical model environment. No full induction is assumed. -/
theorem bodySubSound (x : Nat) (n : M) (p : Body) (hb : NoBinder x p)
    (e : M) (h : RawHas (bodySubM x n p) e) :
    General.Form.holds ((packedEnv e).update x n) p.form := by
  induction p generalizing e with
  | eq t u =>
    have ht:=atomOnlyRaw false false (termSubM x n t) (termSubM x n u) e (rawView _ _ h)
    rw [termSubValue,termSubValue] at ht
    exact ht
  | lt t u =>
    have ht:=atomOnlyRaw true false (termSubM x n t) (termSubM x n u) e (rawView _ _ h)
    rw [termSubValue,termSubValue] at ht
    exact ht
  | negEq t u =>
    have ht:=atomOnlyRaw false true (termSubM x n t) (termSubM x n u) e (rawView _ _ h)
    rw [termSubValue,termSubValue] at ht
    intro he
    change termValueM ((packedEnv e).update x n) t=termValueM ((packedEnv e).update x n) u at he
    rcases ht with a|b
    · rw [he] at a;exact notLT _ a
    · rw [he] at b;exact notLT _ b
  | negLt t u =>
    have ht:=atomOnlyRaw true true (termSubM x n t) (termSubM x n u) e (rawView _ _ h)
    rw [termSubValue,termSubValue] at ht
    intro lt
    exact notLT _ (leTrans lt (lePred ht))
  | and p q ih jh =>
    have h' := binaryOnlyRaw false (bodySubM x n p) (bodySubM x n q) e (rawView _ _ h)
    have a:=ih hb.1 e h'.1
    have b:=jh hb.2 e h'.2
    change ¬(General.Form.holds ((packedEnv e).update x n) p.form→¬General.Form.holds ((packedEnv e).update x n) q.form)
    exact fun hc=>hc a b
  | or p q ih jh =>
    have h' := binaryOnlyRaw true (bodySubM x n p) (bodySubM x n q) e (rawView _ _ h)
    change (¬General.Form.holds ((packedEnv e).update x n) p.form)→General.Form.holds ((packedEnv e).update x n) q.form
    intro ng
    rcases h' with a|b
    · exact False.elim (ng (ih hb.1 e a))
    · exact jh hb.2 e b
  | ex y p ih =>
    obtain ⟨v,f,hf,hu⟩:=exOnlyRaw (lit y) (bodySubM x n p) e (rawView _ _ h)
    have res:=ih hb.2 f hf
    rw [envRelUpdate' _ _ _ _ hu,env_update_comm _ hb.1] at res
    change ¬∀ v,¬General.Form.holds (((packedEnv e).update x n).update y v) p.form
    exact fun bad=>bad v res
  | bAll y b p fresh ih =>
    change ∀ i,termValueM (((packedEnv e).update x n).update y i) (.var y)<ₚ
      termValueM (((packedEnv e).update x n).update y i) b→
      General.Form.holds (((packedEnv e).update x n).update y i) p.form
    intro i hi
    rw [eval_update_of_not_mem _ _ _ _ fresh] at hi
    simp only [termValueM,General.Env.update,ite_true] at hi
    rw [← termSubValue] at hi
    obtain ⟨f,hf,hu⟩:=allOnlyRaw (lit y) (termSubM x n b) (bodySubM x n p) e (rawView _ _ h) i hi
    have res:=ih hb.2 f hf
    rwa [envRelUpdate' _ _ _ _ hu,env_update_comm _ hb.1] at res

#print axioms bodySubExact
#print axioms bodySubSound
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
