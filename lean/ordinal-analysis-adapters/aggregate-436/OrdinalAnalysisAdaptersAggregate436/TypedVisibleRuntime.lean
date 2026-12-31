import OrdinalAnalysisAdaptersAggregate436.PrimitiveRelation
import OrdinalAnalysisAdaptersAggregate436.ErasedSubstitutionAdmission
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrderCPS OrderFormation OrderGradedTyping OrderPotential
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape
open NativeLongAsk.TypeDenotation

theorem orderCtxKinded (i : Nat) (a : Ty) (h : orderCtx[i]?=some a) : Kinded [.star] a .star := by
  have hlt : i<6 := (List.getElem?_eq_some_iff.mp h).choose
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [orderCtx] at h;subst a
  · exact .var rfl
  · exact .var rfl
  · exact .arr (.var rfl) (.arr (.var rfl) (.var rfl))
  · exact .arr (.var rfl) (.arr (.var rfl) (.var rfl))
  · exact .arr (.var rfl) (.var rfl)
  · exact .arr (.arr (cnGraded 0 [.star]).kinded (.var rfl)) (.var rfl)

def focusBranch (K : Term) (f : Value) : Value :=
  .closure (.app (.app (.var 1) (numeralValue answerType (.var 0))) (K.ren (·+2))) (f::primitiveEnv)

theorem focusQueryEval {a : Ty} {K fv : Term} {f : Value} (hf : Eval fv primitiveEnv f) :
    Eval (.app (typedQueryCont answerType a (.var 1) (.var 2) (.var 5) K) fv) primitiveEnv
      (.add (.indexed (focusBranch K f)) .one) := by
  exact .app (.lam _ _ _) hf (.closure (.app (.app (.var rfl) (.app (.var rfl) (.lam _ _ _) (.sum _)) (.plus _))
    (.var rfl) (.plusLeft _ _)))

theorem focusBranchEval {K : Term} {f p q r : Value} {n : Nat}
    (hp : Apply f (cpsNumeralValue answerType n (f::primitiveEnv)) p)
    (hq : Eval (K.ren (·+2)) (numeral n::f::primitiveEnv) q)
    (hr : Apply p q r) : Apply (focusBranch K f) (numeral n) r :=
  .closure (.app (.app (.var rfl) (cpsNumeralEval _ _ _) hp) hq hr)

/-- At the actual typed query focus, the target is an indexed sum
followed by one terminal marker. The literal and dynamically induced
numerals have equal address observations after this very continuation. -/
theorem focusQueryChild {g : Nat} {a : Ty} {fv K : Term}
    (hf : GTyped g [.star] orderCtx fv (V answerType (.arr CN a))) (pf : Pure fv)
    (hk : GTyped g [.star] orderCtx K (.arr (V answerType a) answerType)) (pk : Pure K) (n : Nat) :
    ∃ f r r',Eval fv primitiveEnv f ∧
      Apply (focusBranch K f) (numeral n) r ∧
      Eval (.app (.app fv (literalNumeralTerm answerType n)) K) primitiveEnv r' ∧
      addressEquality.rel r r' := by
  obtain ⟨F,hF,f,f',ef,ef',rf⟩ := GTyped.relational hf pf (focusCtxOK g) (e:=orderRelEnv) rfl orderCtxKinded primitiveRelated
  obtain ⟨Q,hQ,k,k',ek,ek',rk⟩ := GTyped.relational hk pk (focusCtxOK g) (e:=orderRelEnv) rfl orderCtxKinded primitiveRelated
  have fe := ef.unique ef'
  have ke := ek.unique ek'
  subst f';subst k'
  change RelDenote orderRelEnv (.arr (V answerType CN) (C answerType (V answerType a))) ⟨.star,F⟩ at hF
  cases hF with
  | @arr _ _ _ N C' hN hC =>
    change RelDenote orderRelEnv (.arr (.arr (V answerType a) answerType) answerType) ⟨.star,C'⟩ at hC
    cases hC with
    | @arr _ _ _ K' R hK hR =>
      have eq : Q=K' := eq_of_heq (Sigma.mk.inj (hQ.unique hK)).2
      have eR : R=addressEquality := eq_of_heq (Sigma.mk.inj (hR.unique denoteOrder)).2
      subst Q;subst R
      obtain ⟨p,p',hp,hp',rp⟩ := rf _ _ (dynamicLiteralRelationAt denoteOrder hN answerType answerType n (f::primitiveEnv) primitiveEnv)
      obtain ⟨q,hq,rq⟩ := evalAfterPrefix ek [numeral n,f]
      obtain ⟨r,r',hr,hr',rr⟩ := rp q k ((K'.congr (.forward rq) (.refl _)).mp rk)
      exact ⟨f,r,r',ef,focusBranchEval hp hq hr,.app (.app ef (.gen _ _ _) hp') ek hr',rr⟩

theorem typedVisibleRuntime {g : Nat} {t u : Term} {n : Nat} {K : Term}
    (w : TypedVisible g t u n K) :
    ∃ v v', SRun (.eval (.app (compileShape 1 2 5 (shape t)) (shape K)) (eraseEnv primitiveEnv)) v ∧
      SRun (.eval (.app (compileShape 1 2 5 (shape u)) (shape K)) (eraseEnv primitiveEnv)) v' ∧
      SAdmits v (.right .unit) ∧
      ∀ a,SAdmits v' a → SAdmits v (.left (.indexed n a)) := by
  obtain ⟨f,r,r',hf,hb,he,hr⟩ := focusQueryChild w.ft w.fp w.kt w.kp n
  have hbefore := (focusQueryEval (a:=w.result) (K:=w.cont) hf).erases
  change SRun (.eval (.app (shape (typedQueryCont answerType w.result (.var 1) (.var 2) (.var 5) w.cont)) (shape w.fv)) (eraseEnv primitiveEnv))
    (eraseVal (.add (.indexed (focusBranch w.cont f)) .one)) at hbefore
  rw [typedQueryShape] at hbefore
  obtain ⟨v,hv,rv⟩ := hbefore.silentBackward w.before
  have hafter := he.erases
  change SRun (.eval (.app (.app (shape w.fv) (shape (literalNumeralTerm answerType n))) (shape w.cont)) (eraseEnv primitiveEnv)) (eraseVal r') at hafter
  rw [literalNumeralShape answerType n 1 2 5] at hafter
  obtain ⟨v',hv',rv'⟩ := hafter.silentBackward w.after
  refine ⟨v,v',hv,hv',(rv.admitsIff _).mpr ((sAdmitsExact _ _).mpr (.right .one)),?_⟩
  intro a ha
  have ha' := (sAdmitsExact _ _).mp ((rv'.admitsIff _).mp ha)
  exact (rv.admitsIff _).mpr ((sAdmitsExact _ _).mpr (.left (.indexed hb ((hr a).mpr ha'))))

#print axioms focusQueryChild
#print axioms typedVisibleRuntime
end NativeLongAsk.OrderSemantic