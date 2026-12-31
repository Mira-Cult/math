import OrdinalAnalysisAdaptersAggregate436.CPSIteratorRuntime
import OrderCPSVisibleFocus
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure OrderCPS

/-- A semantic proper-type relation stable under the existing exact
closure-environment equivalence. No proof or game data appears. -/
structure StableValueRelation where
  rel : Value→Value→Prop
  congr : ∀ {a b c d}, ValueEquiv a b→ValueEquiv c d→(rel a c ↔ rel b d)

def StableValueRelation.arrow (A B : StableValueRelation) : StableValueRelation where
  rel f g := ∀ x y,A.rel x y→∃ p q,Apply f x p ∧ Apply g y q ∧ B.rel p q
  congr := by
    intro a b c d e f
    constructor
    · intro h x y hxy
      obtain ⟨p,q,hp,hq,hr⟩ := h x y hxy
      obtain ⟨p',hp',rp⟩ := hp.functionEquiv e
      obtain ⟨q',hq',rq⟩ := hq.functionEquiv f
      exact ⟨p',q',hp',hq',(B.congr rp rq).mp hr⟩
    · intro h x y hxy
      obtain ⟨p,q,hp,hq,hr⟩ := h x y hxy
      obtain ⟨p',hp',rp⟩ := hp.functionEquiv e.symm
      obtain ⟨q',hq',rq⟩ := hq.functionEquiv f.symm
      exact ⟨p',q',hp',hq',(B.congr rp rq).mp hr⟩

def StableValueRelation.cont (R A : StableValueRelation) : StableValueRelation := A.arrow R
def StableValueRelation.comp (R A : StableValueRelation) : StableValueRelation := (R.cont A).arrow R

def addressEquality : StableValueRelation where
  rel a b := ∀ x,Admits a x ↔ Admits b x
  congr := by
    intro a b c d e f
    constructor
    · intro h x
      exact ⟨fun hb=>f.admits ((h x).mp (e.symm.admits hb)),
        fun hd=>e.admits ((h x).mpr (f.symm.admits hd))⟩
    · intro h x
      exact ⟨fun ha=>f.symm.admits ((h x).mp (e.admits ha)),
        fun hc=>e.symm.admits ((h x).mpr (f.admits hc))⟩

theorem miniContRelated {R X : StableValueRelation} {f g k l : Value}
    (hf : (X.arrow (R.comp X)).rel f g) (hk : (R.cont X).rel k l) :
    (R.cont X).rel (miniCont f k) (miniCont g l) := by
  intro a b h
  obtain ⟨p,q,hp,hq,rp⟩ := hf a b h
  obtain ⟨x,y,hx,hy,rx⟩ := rp k l hk
  exact ⟨x,y,.closure (.app (.app (.var rfl) (.var rfl) hp) (.var rfl) hx),
    .closure (.app (.app (.var rfl) (.var rfl) hq) (.var rfl) hy),rx⟩

/-- The two iterators are related at arbitrary stable proper-type
relations, not only for identical arguments or natural outputs. -/
theorem iterRelated {R X : StableValueRelation} {f g x y k l : Value}
    (hf : (X.arrow (R.comp X)).rel f g) (hx : X.rel x y) (hk : (R.cont X).rel k l) (n : Nat) :
    ∃ a b,IterApplies f x n k a ∧ IterApplies g y n l b ∧ R.rel a b := by
  induction n generalizing k l with
  | zero =>
    obtain ⟨a,b,ha,hb,hr⟩ := hk x y hx
    exact ⟨a,b,.zero ha,.zero hb,hr⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,hr⟩ := ih (miniContRelated hf hk)
    exact ⟨a,b,.succ ha,.succ hb,hr⟩

theorem foldVsIteratorRelated {R X : StableValueRelation} {T U : Ty}
    {x y h f g k₀ nu : Value} {e p : List Value} {n : Nat}
    (hf : (X.arrow (R.comp X)).rel f g) (hx : X.rel x y) :
    (R.comp X).rel (foldValue T (x::h::f::k₀::nu::e) n)
      (iterateCompValue U n (y::g::p)) := by
  intro k l hk
  obtain ⟨a,b,ha,hb,hr⟩ := iterRelated hf hx hk n
  obtain ⟨z,hp,rp⟩ := foldIterationForward (R:=T) (h:=h) (k₀:=k₀) (nu:=nu) (e:=e) ha
  obtain ⟨q,hq,rq⟩ := iterateCompForward (R:=U) (e:=p) hb
  exact ⟨z,q,hp,hq,(R.congr rp rq).mp hr⟩

/-- The actual literal source numeral's CPS value. Its outer
specialization/function/argument spine is the same as the dynamic
numeral. Only its iterator is the independently compiled literal
Church body, with the two continuation slots skipped. -/
def numeralSlots : Nat→Nat
  | 0=>0
  | 1=>2
  | i+2=>i+4

def literalIter (R : Ty) (n : Nat) : Term :=
  (iterateComp (numeralAnswer R) n).ren numeralSlots

def literalArgBody (R : Ty) (n : Nat) : Term :=
  .app (.var 0) (.lam numeralX (literalIter R n))
def literalFnBody (R : Ty) (n : Nat) : Term :=
  .lam (kont (numeralAnswer R) (numeralF R)) (literalArgBody R n)
def literalSpecBody (R : Ty) (n : Nat) : Term :=
  .app (.var 0) (.lam (numeralF R) (literalFnBody R n))
def literalNumeralValue (R : Ty) (n : Nat) (e : List Value) : Value :=
  .poly (.lam (kont (numeralAnswer R) (numeralG R)) (literalSpecBody R n)) e
def literalSpecialized (R : Ty) (n : Nat) (e : List Value) : Value :=
  .closure (literalSpecBody R n) e
def literalFunction (R : Ty) (n : Nat) (e : List Value) (k : Value) : Value :=
  .closure (literalFnBody R n) (k::e)
def literalFunctionResult (R : Ty) (n : Nat) (e : List Value) (k f : Value) : Value :=
  .closure (literalArgBody R n) (f::k::e)
def literalArgument (R : Ty) (n : Nat) (e : List Value) (k f h : Value) : Value :=
  .closure (literalIter R n) (h::f::k::e)

theorem literalSpecRun (R : Ty) (n : Nat) (e : List Value) :
    Specialize (literalNumeralValue R n e) (literalSpecialized R n e) := .poly (.lam _ _ _)
theorem literalSpecApply {R : Ty} {n : Nat} {e : List Value} {k r : Value}
    (hr : Apply k (literalFunction R n e k) r) :
    Apply (literalSpecialized R n e) k r := .closure (.app (.var rfl) (.lam _ _ _) hr)
theorem literalFnApply (R : Ty) (n : Nat) (e : List Value) (k f : Value) :
    Apply (literalFunction R n e k) f (literalFunctionResult R n e k f) := .closure (.lam _ _ _)
theorem literalFnResultApply {R : Ty} {n : Nat} {e : List Value} {k f h r : Value}
    (hr : Apply h (literalArgument R n e k f h) r) :
    Apply (literalFunctionResult R n e k f) h r := .closure (.app (.var rfl) (.lam _ _ _) hr)

theorem numeralSlotsEnv (x f h k : Value) (e : List Value) :
    EnvMatch numeralSlots (x::f::e) (x::h::f::k::e) := by
  constructor
  · intro i
    rcases i with _|i
    · rfl
    rcases i with _|i
    · rfl
    · rfl
  · intro i v hv
    exact ⟨v,by
      rcases i with _|i
      · exact hv
      rcases i with _|i
      · exact hv
      · exact hv,.refl _⟩

theorem literalArgRun (R : Ty) (n : Nat) (e : List Value) (k f h x : Value) :
    ∃ w, Apply (literalArgument R n e k f h) x w ∧
      ValueEquiv (iterateCompValue (numeralAnswer R) n (x::f::e)) w := by
  obtain ⟨w,hw,rw⟩ := (iterateCompEval (numeralAnswer R) n (x::f::e)).forward
    (.eval (.ren _ _) (numeralSlotsEnv x f h k e))
  exact ⟨w,.closure hw,.forward rw⟩

def stableCPSNumeral (R : StableValueRelation) (f g : Value) : Prop :=
  ∀ X : StableValueRelation,
    let F := X.arrow (R.comp X)
    let G := F.arrow (R.comp F)
    ∃ a b,Specialize f a ∧ Specialize g b ∧ (R.comp G).rel a b

/-- Full typed dynamic/literal Church-numeral relation, including
partially applied values. X ranges over arbitrary stable relations,
and the answer relation R is arbitrary too. -/
theorem dynamicLiteralNumeralRelated (T U : Ty) (R : StableValueRelation) (n : Nat)
    (e p : List Value) :
    stableCPSNumeral R (cpsNumeralValue T n e) (literalNumeralValue U n p) := by
  intro X
  refine ⟨_,_,cpsNumeralSpecRun _ _ _,literalSpecRun _ _ _,?_⟩
  intro k l hk
  have hFun : ((X.arrow (R.comp X)).arrow (R.comp (X.arrow (R.comp X)))).rel
      (cpsNumeralFunction T n e k) (literalFunction U n p l) := by
    intro f g hf
    refine ⟨_,_,cpsNumeralFnApply _ _ _ _ _,literalFnApply _ _ _ _ _,?_⟩
    intro h j hh
    have hArg : (X.arrow (R.comp X)).rel (cpsNumeralArgument T n e k f h) (literalArgument U n p l g j) := by
      intro x y hx
      obtain ⟨w,hw,rw⟩ := literalArgRun U n p l g j y
      exact ⟨_,w,cpsNumeralArgApply _ _ _ _ _ _ _,hw,
        ((R.comp X).congr (.refl _) rw).mp (foldVsIteratorRelated hf hx)⟩
    obtain ⟨x,y,hx,hy,hxy⟩ := hh _ _ hArg
    exact ⟨x,y,cpsNumeralFnResultApply hx,literalFnResultApply hy,hxy⟩
  obtain ⟨x,y,hx,hy,hxy⟩ := hk _ _ hFun
  exact ⟨x,y,cpsNumeralSpecApply hx,literalSpecApply hy,hxy⟩

def literalNumeralTerm (R : Ty) (n : Nat) : Term :=
  .gen .star (.lam (kont (numeralAnswer R) (numeralG R)) (literalSpecBody R n))

theorem literalNumeralShape (R : Ty) (n o p s : Nat) :
    shape (literalNumeralTerm R n)=compileValueShape o p s (NativeLongAsk.OrderTraversalShape.S.num n) := by
  simp only [literalNumeralTerm,literalSpecBody,literalFnBody,literalArgBody,literalIter,
    shape,shapeRen,compileValueShape,NativeLongAsk.OrderTraversalShape.S.num,NativeLongAsk.numeral,
    compileShape,sReturn,Shape.ren]
  rw [iterateCompShape (numeralAnswer R) (o+2) (p+2) (s+2)]
  simp only [NativeLongAsk.OrderTraversalShape.S.renComp]
  congr
  funext i
  rcases i with _|i
  · rfl
  rcases i with _|i <;> rfl

#print axioms literalNumeralShape
#print axioms iterRelated
#print axioms foldVsIteratorRelated
#print axioms dynamicLiteralNumeralRelated
end NativeLongAsk.OrderSemantic