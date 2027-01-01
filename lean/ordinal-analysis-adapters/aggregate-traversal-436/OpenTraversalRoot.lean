import OpenTraversalShape
import NativeSelectedSemantics

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk NativeQuery.NativeAnnotationErasure OrderTraversalShape OrdinalAnalysis OrderFormation OrderPotential OrderGradedTyping

theorem GTyped.renFixed {g : Nat} {Δ : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : GTyped g Δ Γ t a) (r : Nat→Nat) (hr : ∀ i<Γ.length,r i=i) : t.ren r=t := by
  induction h generalizing r with
  | var h _=>
    exact congrArg Term.var (hr _ (List.getElem?_eq_some_iff.mp h).choose)
  | lam _ _ ih=>
    apply congrArg (Term.lam _)
    apply ih
    intro i hi
    cases i with
    | zero=>rfl
    | succ i=>simp [upRen,hr i (by simp at hi;omega)]
  | app _ _ iff ia=>simp [Term.ren,iff r hr,ia r hr]
  | gen _ _ ih=>
    apply congrArg (Term.gen _)
    exact ih r (by simpa using hr)
  | spec _ _ ih=>simp [Term.ren,ih r hr]
  | ask _ ih=>simp [Term.ren,ih r hr]
  | conv _ _ ih=>exact ih r hr

def expandedPrimitiveEnv (x : Value) := primitiveEnv++[x]

def expandedSum (x : Value) : Value :=
  .closure (.app (.var 6) (.lam CN (.app (.var 1) (numLift (.var 0))))) (expandedPrimitiveEnv x)

def wrapperPrefix (x : Value) : List Value :=
  [.zero,.one,.plus,.times,.power,expandedSum x,x,.plus]++primitiveEnv

def wrapperEnv (x : Value) : List Value := wrapperPrefix x++[x]

theorem sumEvalExpanded (x : Value) : Eval sumPotential (expandedPrimitiveEnv x) (expandedSum x) :=
  .lam _ _ _

theorem ordinaryWrapOpenEval {t : Term} {v x : Value}
    (h : Eval t (wrapperEnv x) v) :
    Eval (ordinaryWrapOpen t) (expandedPrimitiveEnv x) v :=
  .app (.app (.app (.app (.app (.app (.app (.app (.lam _ _ _)
    (.var rfl) (.closure (.lam _ _ _)))
    (.var rfl) (.closure (.lam _ _ _)))
    (sumEvalExpanded x) (.closure (.lam _ _ _)))
    (.var rfl) (.closure (.lam _ _ _)))
    (.var rfl) (.closure (.lam _ _ _)))
    (.var rfl) (.closure (.lam _ _ _)))
    (.var rfl) (.closure (.lam _ _ _)))
    (.var rfl) (.closure h)

theorem expandedSumRel (x : Value) : RenVal rootSumPotential (expandedSum x) := by
  let body := Term.app (.var 6) (.lam CN (.app (.var 1) (numLift (.var 0))))
  let r:=skipSuffix primitiveEnv.length
  have e : body.ren (upRen r)=body := rfl
  have ht := TermMatch.ren body (upRen r)
  rw [e] at ht
  exact (appendEnvMatch primitiveEnv x).closure ht

theorem EnvMatch.consId {e p : List Value} {a b : Value}
    (h : EnvMatch id e p) (hr : RenVal a b) : EnvMatch id (a::e) (b::p) := by
  have e' : upRen id=id := by funext i;cases i <;> rfl
  exact e' ▸ h.cons hr

theorem EnvMatch.suffix {e p : List Value} (h : EnvMatch id e p) (hl : e.length=p.length) (x : Value) :
    EnvMatch (skipSuffix e.length) e (p++[x]) := by
  constructor
  · intro i
    rw [hl,appendLookup]
    exact h.absent i
  · intro i v hv
    obtain ⟨w,hw,hr⟩:=h.present i v hv
    exact ⟨w,by rw [hl,appendLookup];exact hw,hr⟩

def originalEnv (x : Value) := (rootPotentialEnv++[x])++[.plus]++primitiveEnv

theorem wrapperMatch (x : Value) :
    EnvMatch (skipSuffix (originalEnv x).length) (originalEnv x) (wrapperEnv x) := by
  have hr : EnvMatch id (originalEnv x) (wrapperPrefix x) :=
    EnvMatch.consId (EnvMatch.consId (EnvMatch.consId (EnvMatch.consId (EnvMatch.consId (EnvMatch.consId (EnvMatch.consId (EnvMatch.consId (EnvMatch.refl primitiveEnv) (.refl .plus)) (.refl x)) (expandedSumRel x)) (.refl .power)) (.refl .times)) (.refl .plus)) (.refl .one)) (.refl .zero)
  exact EnvMatch.suffix hr rfl x

theorem wrapperEvalRel {g b : Nat} {p : SemanticPotential g openRoot}
    (hp : (semanticAlgebra g).synth b b openRoot=some p)
    {x v : Value} (h : Eval p.term (originalEnv x) v) :
    ∃ w,Eval (ordinaryWrapOpen p.term) (expandedPrimitiveEnv x) w ∧ RenVal v w := by
  have hg : GTyped g [.star] (targetContext openRoot) p.term I := synthGraded hp
  have e : p.term.ren (skipSuffix (originalEnv x).length)=p.term := GTyped.renFixed hg _ (by
    intro i hi
    have hi' : i<8 := hi
    have hlen : (originalEnv x).length=14 := rfl
    simp [skipSuffix,hlen,show i<14 from by omega])
  obtain ⟨w,hw,hr⟩:=Run.forward h (.eval (e ▸ TermMatch.ren p.term _) (wrapperMatch x))
  exact ⟨w,ordinaryWrapOpenEval hw,hr⟩

theorem ShapeMeaning.forward {v w : Value} {s : Shape}
    (h : ShapeMeaning v s) (hr : RenVal v w) : ShapeMeaning w s := by
  induction h generalizing w with
  | atom=>
    unfold marker at hr
    cases hr with
    | refl=>exact .atom
    | add a b=>cases a;cases b;exact .atom
  | zero=>cases hr;exact .zero
  | one=>cases hr;exact .one
  | add ha hb ia ib=>
    cases hr with
    | refl=>exact .add ha hb
    | add ra rb=>exact .add (ia ra) (ib rb)
  | product ha hb ia ib=>
    cases hr with
    | refl=>exact .product ha hb
    | product ra rb=>exact .product (ia ra) (ib rb)
  | exp ha ia=>
    cases hr with
    | refl=>exact .exp ha
    | exp ra=>exact .exp (ia ra)
  | indexed happ hm ih=>
    cases hr with
    | refl=>exact .indexed happ hm
    | indexed rf=>
      have hs := fun n=>Run.forward (happ n) (.app rf (.refl _))
      exact .indexed (fun n=>(Classical.choose_spec (hs n)).1) (fun n=>ih n (Classical.choose_spec (hs n)).2)

theorem ShapeMeaning.unique {v : Value} {s t : Shape} (h : ShapeMeaning v s) (h' : ShapeMeaning v t) : s=t := by
  induction h generalizing t with
  | atom=>cases h' with
    | atom=>rfl
    | add h _=>cases h
  | zero=>cases h';rfl
  | one=>cases h';rfl
  | add ha hb ia ib=>
    cases h' with
    | atom=>cases ha
    | add ha' hb'=>rw [ia ha',ib hb']
  | product ha hb ia ib=>cases h' with | product ha' hb'=>rw [ia ha',ib hb']
  | exp ha ia=>cases h' with | exp ha'=>rw [ia ha']
  | indexed hr hm ih=>
    cases h' with
    | indexed hr' hm'=>
      congr 1
      funext n
      have e:=Run.unique (hr n) (hr' n)
      exact ih n (e.symm ▸ hm' n)

theorem MarkedValue.eraseEnvAppend (input : Value) (a b : List MarkedValue) :
    eraseEnv input (a++b)=eraseEnv input a++eraseEnv input b := by
  induction a with | nil=>rfl | cons x xs ih=>simp [eraseEnv,ih]

theorem MarkedValue.realizeEnvAppend (a b : List MarkedValue) :
    realizeEnv (a++b)=realizeEnv a++realizeEnv b := by
  induction a with | nil=>rfl | cons x xs ih=>simp [realizeEnv,ih]

def markedPrimitives : List MarkedValue := MarkedValue.ofEnv primitiveEnv++[.atom]

theorem markedPrimitivesErase (x : Value) : MarkedValue.eraseEnv x markedPrimitives=expandedPrimitiveEnv x := by
  simp [markedPrimitives,MarkedValue.eraseEnvAppend,MarkedValue.eraseOfEnv,MarkedValue.eraseEnv,MarkedValue.erase,expandedPrimitiveEnv]

/-- Actual closing substitution uses precisely the seven coupled
primitive realizers, including its extra atom parameter. -/
theorem closeOpenShape (t : Term) :
    shape (closeOpenOrder t)=(MarkedTask.eval t markedPrimitives).realize := by
  unfold closeOpenOrder MarkedTask.realize
  rw [shapeSub,shapeTySub]
  congr 1
  funext i
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  · rfl

theorem openStageTraversalRealizes {g b : Nat} {t : Term}
    (ht : openStageTraversal g b=some t) :
    ∃ m : MarkedValue, ShapeTraversal (stageShape g b) m ∧
      ∃ u,NativeLazyReceipt.Silent t u ∧ shape u=.app m.realize (S.num 0) := by
  unfold openStageTraversal openStageTerm at ht
  cases hp : (semanticAlgebra g).synth b b openRoot with
  | none=>simp [hp] at ht
  | some p=>
    simp [hp] at ht
    subst t
    obtain ⟨a,w,A,ha,hm,hw,hs,_⟩:=openPotentialShapeExact p
    obtain ⟨a',ha',hrel⟩:=wrapperEvalRel hp (x:=.zero) ha
    obtain ⟨w',hw',hrw⟩:=wrapperEvalRel hp (x:=marker) hw
    obtain ⟨m,hmv,hmr,hms⟩:=Run.markedEval ha' (.eval (ordinaryWrapOpen p.term) markedPrimitives)
      (by rw [MarkedTask.erase,markedPrimitivesErase])
    have ee : m.erase marker=w' := Run.unique (by simpa only [MarkedTask.erase,markedPrimitivesErase] using hmr) hw'
    obtain ⟨s,hss,hst,_⟩:=MarkedValue.toShapeTraversal (hm.forward hrel) hmv
    have es := ShapeMeaning.unique (ee ▸ hss) (hs.forward hrw)
    have ep : stageShape g b=openPotentialShape p := by simp [stageShape,hp]
    rw [ep,←es]
    obtain ⟨u,hu,eu⟩:=S.liftSilent hms (closeOpenOrder (ordinaryWrapOpen p.term)) (closeOpenShape _)
    exact ⟨m,hst,.app u (NativeLongAsk.numeral 0),NativeQuery.NativeSelectedSemantics.silentAppL hu _,by simp [shape,eu];rfl⟩

#print axioms openStageTraversalRealizes
end NativeLongAsk.OrderSemantic.OpenAggregate
