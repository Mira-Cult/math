import OrderCPSGraded
import OrderCPSVisibleFocus
import OrderSelectedPreservation
set_option autoImplicit false
namespace NativeLongAsk.OrderCPS
open NativeLongAsk OrderPotential OrderFormation OrderGradedTyping
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape

theorem focusCtxOK (g : Nat) : ContextOK g [.star] := by
  intro i k h
  cases i with
  | zero=>simp at h;subst k;exact allowedStar _
  | succ i=>simp at h

theorem focusAnswerGrade (g : Nat) : Graded g [.star] answerType .star := .var rfl (allowedStar _)

theorem focusCompile {g : Nat} {t : Term} {A : Ty} (h : GTyped g [.star] [] t A) :
    ∃ p,GTyped g [.star] orderCtx p (C answerType (V answerType A)) ∧
      Pure p ∧ shape p=compileShape 1 2 5 (shape t) := by
  let hR:=focusAnswerGrade g
  obtain ⟨p,cp,tp,qp⟩ := compilesG h (focusCtxOK g) hR (Γ':=orderCtx) (fun _ _ h=>by simp at h)
    (.var (i:=1) rfl hR) (.var (i:=2) rfl (.arr hR (.arr hR hR)))
    (.var (i:=5) rfl (.arr (.arr (cnGraded _ _) hR) hR)) (.var _) (.var _) (.var _)
  exact ⟨p,tp,qp,cp.shapeExact rfl rfl rfl⟩

theorem focusValue {g : Nat} {t : Term} {A : Ty} (h : GTyped g [.star] [] t A)
    (hv : NativeLongAsk.Value t) :
    ∃ p,GTyped g [.star] orderCtx p (V answerType A) ∧ Pure p ∧ NativeLongAsk.Value p ∧
      shape p=compileValueShape 1 2 5 (shape t) := by
  let hR:=focusAnswerGrade g
  cases hv with
  | lam a b =>
    cases h.head (focusCtxOK g) with
    | lam ha hb c =>
      have hΓ : ContextTranslates answerType [] orderCtx := fun _ _ h=>by simp at h
      obtain ⟨p,cp,tp,qp⟩ := compilesG hb (focusCtxOK g) hR (hΓ.cons a)
        (.var (i:=2) rfl hR) (.var (i:=3) rfl (.arr hR (.arr hR hR)))
        (.var (i:=6) rfl (.arr (.arr (cnGraded _ _) hR) hR)) (.var _) (.var _) (.var _)
      exact ⟨.lam (V answerType a) p,.conv (.lam (vGraded ha hR) tp) (vConversion c hR),
        .lam qp,.lam _ _,by simp [shape,compileValueShape,cp.shapeExact (o:=2) (p:=3) (s:=6) rfl rfl rfl]⟩
  | gen k b =>
    cases h.head (focusCtxOK g) with
    | gen hk hb c =>
      let R' := answerType.ren (·+1)
      let hR' := hR.weak k
      have hΓ : ContextTranslates R' [] (orderCtx.map fun a=>a.ren (·+1)) := fun _ _ h=>by simp at h
      have ho : GTyped g [k,.star] (orderCtx.map fun a=>a.ren (·+1)) (.var 1) R' := .var rfl hR'
      have hp : GTyped g [k,.star] (orderCtx.map fun a=>a.ren (·+1)) (.var 2) (.arr R' (.arr R' R')) := .var rfl (.arr hR' (.arr hR' hR'))
      have hs : GTyped g [k,.star] (orderCtx.map fun a=>a.ren (·+1)) (.var 5) (.arr (.arr CN R') R') :=
        .var rfl (.arr (.arr (cnGraded _ _) hR') hR')
      obtain ⟨p,cp,tp,qp⟩ := compilesG hb ((focusCtxOK g).cons hk) hR' hΓ ho hp hs (.var _) (.var _) (.var _)
      exact ⟨.gen k p,.conv (.gen hk tp) (vConversion c hR),.gen qp,.gen _ _,
        by simp [shape,compileValueShape,cp.shapeExact (o:=1) (p:=2) (s:=5) rfl rfl rfl]⟩

def typedArgumentCont (R a b : Ty) (x k : Term) : Term :=
  .lam (V R (.arr a b)) (.app (x.ren (·+1))
    (.lam (V R a) (.app (.app (.var 1) (.var 0)) (k.ren (·+2)))))

def typedInvokeCont (R a : Ty) (f k : Term) : Term :=
  .lam (V R a) (.app (.app (f.ren (·+1)) (.var 0)) (k.ren (·+1)))

def typedSpecializationCont (R : Ty) (j : Kind) (b a : Ty) (K : Term) : Term :=
  .lam (V R (.all j b)) (.app (.spec (.var 0) (V R a)) (K.ren (·+1)))

def typedQueryCont (R a : Ty) (one plus sum K : Term) : Term :=
  .lam (V R (.arr CN a)) (.app (.app (plus.ren (·+1))
    (.app (sum.ren (·+1)) (.lam CN (.app (.app (.var 1) (numeralValue R (.var 0))) (K.ren (·+2))))))
    (one.ren (·+1)))

theorem typedArgumentContG {g : Nat} {a b : Ty} {x K : Term}
    (ha : Graded g [.star] a .star) (hb : Graded g [.star] b .star)
    (hx : GTyped g [.star] orderCtx x (C answerType (V answerType a)))
    (hK : GTyped g [.star] orderCtx K (.arr (V answerType b) answerType)) :
    GTyped g [.star] orderCtx (typedArgumentCont answerType a b x K)
      (.arr (V answerType (.arr a b)) answerType) := by
  let r:=focusAnswerGrade g
  let av:=vGraded ha r
  let bv:=vGraded hb r
  let fv:=vGraded (.arr ha hb) r
  exact .lam fv (.app (hx.ren (·+1) (fun _ _ h=>h))
    (.lam av (.app (.app (.var rfl fv) (.var rfl av)) (hK.ren (·+2) (fun _ _ h=>h)))))

theorem typedInvokeContG {g : Nat} {a b : Ty} {f K : Term}
    (ha : Graded g [.star] a .star)
    (hf : GTyped g [.star] orderCtx f (V answerType (.arr a b)))
    (hK : GTyped g [.star] orderCtx K (.arr (V answerType b) answerType)) :
    GTyped g [.star] orderCtx (typedInvokeCont answerType a f K)
      (.arr (V answerType a) answerType) :=
  .lam (vGraded ha (focusAnswerGrade g))
    (.app (.app (hf.ren (·+1) (fun _ _ h=>h)) (.var rfl (vGraded ha (focusAnswerGrade g))))
      (hK.ren (·+1) (fun _ _ h=>h)))

theorem typedSpecializationContG {g : Nat} {j : Kind} {b a : Ty} {K : Term}
    (hj : AllowedKind g j) (hb : Graded g [j,.star] b .star) (ha : Graded g [.star] a j)
    (hK : GTyped g [.star] orderCtx K (.arr (V answerType (b.plug a)) answerType)) :
    GTyped g [.star] orderCtx (typedSpecializationCont answerType j b a K)
      (.arr (V answerType (.all j b)) answerType) := by
  let r:=focusAnswerGrade g
  apply GTyped.lam (vGraded (.all hj hb) r)
  have hs := GTyped.spec
    (GTyped.var (g:=g) (Δ:=[.star]) (Γ:=V answerType (.all j b)::orderCtx) (i:=0) rfl
      (vGraded (.all hj hb) r)) (vGraded ha r)
  change GTyped _ _ _ (.spec (.var 0) (V answerType a))
    ((C (answerType.ren (·+1)) (V (answerType.ren (·+1)) b)).plug (V answerType a)) at hs
  have eq : (C (answerType.ren (·+1)) (V (answerType.ren (·+1)) b)).plug (V answerType a) =
      C answerType (V answerType (b.plug a)) := by
    unfold C
    change Ty.arr (.arr ((V (answerType.ren (·+1)) b).plug (V answerType a))
      ((answerType.ren (·+1)).plug (V answerType a))) ((answerType.ren (·+1)).plug (V answerType a)) = _
    rw [Ty.plug_lift,←vPlug]
  rw [eq] at hs
  exact .app hs (hK.ren (·+1) (fun _ _ h=>h))

theorem typedQueryContG {g : Nat} {a : Ty} {K : Term} (ha : Graded g [.star] a .star)
    (hK : GTyped g [.star] orderCtx K (.arr (V answerType a) answerType)) :
    GTyped g [.star] orderCtx (typedQueryCont answerType a (.var 1) (.var 2) (.var 5) K)
      (.arr (V answerType (.arr CN a)) answerType) := by
  let r:=focusAnswerGrade g
  let n:=cnGraded g [.star]
  let av:=vGraded ha r
  let nv:=vGraded n r
  let fv:=vGraded (.arr n ha) r
  exact .lam fv (.app (.app (.var rfl (.arr r (.arr r r)))
    (.app (.var rfl (.arr (.arr n r) r))
      (.lam n (.app (.app (.var rfl fv) (numeralValueG r (.var rfl n)))
        (hK.ren (·+2) (fun _ _ h=>h)))))) (.var rfl r))

theorem typedArgumentShape (R a b : Ty) (x k : Term) :
    shape (typedArgumentCont R a b x k)=argumentCont (shape x) (shape k) := by
  simp [typedArgumentCont,argumentCont,shape,shapeRen]
theorem typedInvokeShape (R a : Ty) (f k : Term) :
    shape (typedInvokeCont R a f k)=invokeCont (shape f) (shape k) := by
  simp [typedInvokeCont,invokeCont,shape,shapeRen]
theorem typedSpecializationShape (R : Ty) (j : Kind) (b a : Ty) (K : Term) :
    shape (typedSpecializationCont R j b a K)=specializationCont (shape K) := by
  simp [typedSpecializationCont,specializationCont,shape,shapeRen]
theorem typedQueryShape (R a : Ty) (one plus sum K : Term) :
    shape (typedQueryCont R a one plus sum K)=queryCont (shape one) (shape plus) (shape sum) (shape K) := by
  simp [typedQueryCont,queryCont,shape,shapeRen,numeralValueShape,sNumeralValue]

theorem typedArgumentPure {R a b : Ty} {x K : Term} (hx : Pure x) (hK : Pure K) :
    Pure (typedArgumentCont R a b x K) :=
  .lam (.app (pureRen hx _) (.lam (.app (.app (.var _) (.var _)) (pureRen hK _))))
theorem typedInvokePure {R a : Ty} {f K : Term} (hf : Pure f) (hK : Pure K) :
    Pure (typedInvokeCont R a f K) := .lam (.app (.app (pureRen hf _) (.var _)) (pureRen hK _))
theorem typedSpecializationPure {R : Ty} {j : Kind} {a b : Ty} {K : Term} (hK : Pure K) :
    Pure (typedSpecializationCont R j b a K) := .lam (.app (.spec (.var _)) (pureRen hK _))
theorem typedQueryPure {R a : Ty} {K : Term} (hK : Pure K) :
    Pure (typedQueryCont R a (.var 1) (.var 2) (.var 5) K) :=
  .lam (.app (.app (.var _) (.app (.var _) (.lam (.app (.app (.var _) (numeralValuePure (.var _))) (pureRen hK _))))) (.var _))

theorem convertKont {g : Nat} {a b : Ty} {K : Term}
    (c : Conversion g [.star] .star a b)
    (h : GTyped g [.star] orderCtx K (.arr (V answerType b) answerType)) :
    GTyped g [.star] orderCtx K (.arr (V answerType a) answerType) :=
  .conv h (Conversion.arrL (.symm (vConversion c (focusAnswerGrade g))) (focusAnswerGrade g))

structure TypedVisible (g : Nat) (t u : Term) (n : Nat) (K : Term) where
  focus : Term
  result : Ty
  fv : Term
  cont : Term
  ft : GTyped g [.star] orderCtx fv (V answerType (.arr CN result))
  fp : Pure fv
  fvalue : NativeLongAsk.Value fv
  kt : GTyped g [.star] orderCtx cont (.arr (V answerType result) answerType)
  kp : Pure cont
  kvalue : NativeLongAsk.Value cont
  before : S.Silent (.app (compileShape 1 2 5 (shape t)) (shape K))
    (.app (queryCont (.var 1) (.var 2) (.var 5) (shape cont)) (shape fv))
  after : S.Silent (.app (compileShape 1 2 5 (shape u)) (shape K))
    (.app (.app (shape fv) (compileValueShape 1 2 5 (S.num n))) (shape cont))

theorem typedVisibleFocusAux {g : Nat} {t u : Term} {label : Option Nat}
    (hs : NativeLongAsk.Selected t label u) (n : Nat) (hn : label=some n)
    {A : Ty} (ht : GTyped g [.star] [] t A)
    {K : Term} (hK : GTyped g [.star] orderCtx K (.arr (V answerType A) answerType))
    (pK : Pure K) (vK : NativeLongAsk.Value K) : Nonempty (TypedVisible g t u n K) := by
  induction hs generalizing A K with
  | beta hx=>contradiction
  | typeBeta k b a=>contradiction
  | @reply f m hf =>
    have e : m=n := Option.some.inj hn
    subst m
    cases ht.head (focusCtxOK g) with
    | @ask _ a _ hf' c =>
      obtain ⟨fv,ft,fp,fvV,hshape⟩ := focusValue hf' hf
      have hfv : S.Value (shape f) := by cases hf <;> constructor
      have hKv : S.Value (shape K) := by cases vK <;> constructor
      exact ⟨⟨f,a,fv,K,ft,fp,fvV,convertKont c hK,pK,vK,
        by rw [hshape];exact queryFocusHead _ _ _ _ _ hfv hKv,
        by rw [hshape];exact replyFocusHead _ _ _ _ _ _ hfv hKv⟩⟩
  | @appL f f' a _ hs ih =>
    cases ht.head (focusCtxOK g) with
    | @app _ _ aTy bTy _ hf ha c =>
      obtain ⟨x,hx,px,ex⟩ := focusCompile ha
      have hR:=focusCtxOK g
      have k := typedArgumentContG (ha.result hR) (c.endpoints.1) hx (convertKont c hK)
      obtain ⟨w⟩ := ih hn hf k (typedArgumentPure px pK) (.lam _ _)
      have e := typedArgumentShape answerType aTy bTy x K
      rw [ex] at e
      have hKv : S.Value (shape K) := by cases vK <;> constructor
      exact ⟨{w with
        before:=.next (sApplyEnter _ _ _ hKv) (e ▸ w.before)
        after:=.next (sApplyEnter _ _ _ hKv) (e ▸ w.after)}⟩
  | @appR f a a' _ hf hs ih =>
    cases ht.head (focusCtxOK g) with
    | @app _ _ aTy bTy _ hf' ha c =>
      obtain ⟨fv,ft,fp,fV,ef⟩ := focusValue hf' hf
      have k := typedInvokeContG (ha.result (focusCtxOK g)) ft (convertKont c hK)
      obtain ⟨w⟩ := ih hn ha k (typedInvokePure fp pK) (.lam _ _)
      have e := typedInvokeShape answerType aTy fv K
      have hKv : S.Value (shape K) := by cases vK <;> constructor
      have hfV : S.Value (shape f) := by cases hf <;> constructor
      have hfv : S.Value (shape fv) := by cases fV <;> constructor
      have retEq := compileValue 1 2 5 hfV
      rw [←ef] at retEq
      refine ⟨{w with before:=?_,after:=?_}⟩
      · simp only [shape,compileShape,retEq]
        exact .next (sApplyEnter _ _ _ hKv) (.next (sReturnApply _ _ (.lam _))
          (.next (argumentContApply _ _ _ hfv) (e ▸ w.before)))
      · simp only [shape,compileShape,retEq]
        exact .next (sApplyEnter _ _ _ hKv) (.next (sReturnApply _ _ (.lam _))
          (.next (argumentContApply _ _ _ hfv) (e ▸ w.after)))
  | @spec f f' a _ hs ih =>
    cases ht.head (focusCtxOK g) with
    | @spec _ j b _ _ hf ha c =>
      have hk:=hf.result (focusCtxOK g)
      cases hk with
      | all hj hb =>
        have k := typedSpecializationContG hj hb ha (convertKont c hK)
        obtain ⟨w⟩ := ih hn hf k (typedSpecializationPure pK) (.lam _ _)
        have e := typedSpecializationShape answerType j b a K
        have hKv : S.Value (shape K) := by cases vK <;> constructor
        exact ⟨{w with
          before:=.next (sSpecEnter _ _ hKv) (e ▸ w.before)
          after:=.next (sSpecEnter _ _ hKv) (e ▸ w.after)}⟩
  | @ask f f' _ hs ih =>
    cases ht.head (focusCtxOK g) with
    | @ask _ a _ hf c =>
      have k := typedQueryContG c.endpoints.1 (convertKont c hK)
      obtain ⟨w⟩ := ih hn hf k (typedQueryPure pK) (.lam _ _)
      have e := typedQueryShape answerType a (.var 1) (.var 2) (.var 5) K
      have hKv : S.Value (shape K) := by cases vK <;> constructor
      exact ⟨{w with
        before:=.next (sAskEnter _ _ _ _ _ hKv) (e ▸ w.before)
        after:=.next (sAskEnter _ _ _ _ _ hKv) (e ▸ w.after)}⟩

#print axioms focusValue
#print axioms typedVisibleFocusAux
end NativeLongAsk.OrderCPS