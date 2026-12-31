import OrdinalAnalysisAdaptersAggregate436.TypedRelationalSemantics
import OrderCPSTypedVisible
import OrderTraversal
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrderFormation OrderGradedTyping OrderPotential OrderCPS
open NativeLongAsk.TypeDenotation

def orderRelEnv : RelEnv := [⟨.star,addressEquality⟩]

theorem denoteOrder : RelDenote orderRelEnv answerType ⟨.star,addressEquality⟩ := .var rfl

def ordinaryNumeralRelation : StableValueRelation :=
  StableValueRelation.all .star (fun X=>(X.arrow X).arrow (X.arrow X))

theorem denoteOrdinaryNumeral (e : RelEnv) :
    RelDenote e CN ⟨.star,ordinaryNumeralRelation⟩ := by
  apply TypeDenotation.Denote.all
  intro X
  have x : RelDenote (⟨.star,X⟩::e) (.var 0) ⟨.star,X⟩ := .var rfl
  exact .arr (.arr x x) (.arr x x)

theorem ordinaryNumeralRelated (n : Nat) : ordinaryNumeralRelation.rel (numeral n) (numeral n) := by
  have p : ∀ n,Pure (iterateBody n) := by
    intro n;induction n with
    | zero=>exact .var _
    | succ n ih=>exact .app (.var _) ih
  obtain ⟨A,hA,x,y,hx,hy,hr⟩ := GTyped.relational (OrderTraversal.numeralG 0 [] [] n)
    (.gen (.lam (.lam (p n)))) (fun _ _ h=>by simp at h) (e:=[]) rfl
    (fun _ _ h=>by simp at h) (v:=[]) (w:=[]) (fun _ _ h=>by simp at h)
  have eq : A=ordinaryNumeralRelation := eq_of_heq (Sigma.mk.inj (hA.unique (denoteOrdinaryNumeral []))).2
  subst A
  rw [hx.unique (numeralEval n),hy.unique (numeralEval n)] at hr
  exact hr

theorem addressAdd {a b c d : Value} (h : addressEquality.rel a b) (k : addressEquality.rel c d) :
    addressEquality.rel (.add a c) (.add b d) := by
  intro x;constructor <;> intro e
  · cases e with
    | left e=>exact .left ((h _).mp e)
    | right e=>exact .right ((k _).mp e)
  · cases e with
    | left e=>exact .left ((h _).mpr e)
    | right e=>exact .right ((k _).mpr e)

theorem addressProduct {a b c d : Value} (h : addressEquality.rel a b) (k : addressEquality.rel c d) :
    addressEquality.rel (.product a c) (.product b d) := by
  intro x;constructor <;> intro e
  · cases e with
    | product e f=>exact .product ((k _).mp e) ((h _).mp f)
  · cases e with
    | product e f=>exact .product ((k _).mpr e) ((h _).mpr f)

theorem addressPower {a b : Value} (h : addressEquality.rel a b) : addressEquality.rel (.exp a) (.exp b) := by
  intro x;constructor <;> intro e
  · cases e with
    | exponent e f=>exact .exponent (fun x hx=>(h x).mp (e x hx)) f
  · cases e with
    | exponent e f=>exact .exponent (fun x hx=>(h x).mpr (e x hx)) f

theorem addressSum {f g : Value} (h : (ordinaryNumeralRelation.arrow addressEquality).rel f g) :
    addressEquality.rel (.indexed f) (.indexed g) := by
  intro x;constructor <;> intro e
  · cases e with
    | @indexed _ v n a hf ha =>
      obtain ⟨p,q,hp,hq,r⟩ := h _ _ (ordinaryNumeralRelated n)
      exact .indexed hq ((r a).mp ((hf.unique hp) ▸ ha))
  · cases e with
    | @indexed _ v n a hg ha =>
      obtain ⟨p,q,hp,hq,r⟩ := h _ _ (ordinaryNumeralRelated n)
      exact .indexed hp ((r a).mpr ((hg.unique hq) ▸ ha))

theorem primitivePlusRelated : (addressEquality.arrow (addressEquality.arrow addressEquality)).rel .plus .plus := by
  intro a b h
  exact ⟨_,_,.plus _,.plus _,fun c d k=>⟨_,_,.plusLeft _ _,.plusLeft _ _,addressAdd h k⟩⟩
theorem primitiveTimesRelated : (addressEquality.arrow (addressEquality.arrow addressEquality)).rel .times .times := by
  intro a b h
  exact ⟨_,_,.times _,.times _,fun c d k=>⟨_,_,.timesLeft _ _,.timesLeft _ _,addressProduct h k⟩⟩
theorem primitivePowerRelated : (addressEquality.arrow addressEquality).rel .power .power :=
  fun _ _ h=>⟨_,_,.power _,.power _,addressPower h⟩
theorem primitiveSumRelated : ((ordinaryNumeralRelation.arrow addressEquality).arrow addressEquality).rel .sum .sum :=
  fun _ _ h=>⟨_,_,.sum _,.sum _,addressSum h⟩

theorem primitiveRelated : RelatedEnv orderRelEnv orderCtx primitiveEnv primitiveEnv := by
  intro i a hi S hs
  have hlt : i<6 := by
    have := List.getElem?_eq_some_iff.mp hi
    exact this.choose
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [orderCtx] at hi
  all_goals subst a
  · have eq : S=addressEquality := eq_of_heq (Sigma.mk.inj (hs.unique denoteOrder)).2
    subst S;exact ⟨.zero,.zero,rfl,rfl,fun _=>Iff.rfl⟩
  · have eq : S=addressEquality := eq_of_heq (Sigma.mk.inj (hs.unique denoteOrder)).2
    subst S;exact ⟨.one,.one,rfl,rfl,fun _=>Iff.rfl⟩
  · have eq := eq_of_heq (Sigma.mk.inj (hs.unique (.arr denoteOrder (.arr denoteOrder denoteOrder)))).2
    subst S;exact ⟨.plus,.plus,rfl,rfl,primitivePlusRelated⟩
  · have eq := eq_of_heq (Sigma.mk.inj (hs.unique (.arr denoteOrder (.arr denoteOrder denoteOrder)))).2
    subst S;exact ⟨.times,.times,rfl,rfl,primitiveTimesRelated⟩
  · have eq := eq_of_heq (Sigma.mk.inj (hs.unique (.arr denoteOrder denoteOrder))).2
    subst S;exact ⟨.power,.power,rfl,rfl,primitivePowerRelated⟩
  · have eq := eq_of_heq (Sigma.mk.inj (hs.unique (.arr (.arr (denoteOrdinaryNumeral _) denoteOrder) denoteOrder))).2
    subst S;exact ⟨.sum,.sum,rfl,rfl,primitiveSumRelated⟩

#print axioms ordinaryNumeralRelated
#print axioms primitiveRelated
end NativeLongAsk.OrderSemantic