import OrdinalAnalysisAdaptersAggregate436.SemanticAlgebra
import OrdinalAnalysisAdaptersAggregate436.Primitives
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation

def Isem : Species := ground.species

def CBody (S : Species) : Species := (S.arrow S).arrow (S.arrow S)
def Nsem : Species := Species.universal .star CBody

theorem rootCN (e : List AnySpecies) : Denote e CN ⟨.star,Nsem⟩ :=
  .all (fun _=>.arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl)))

def rootTypes : List AnySpecies := [⟨.star,Isem⟩]

def rootSpecies : List Species :=
  [Isem,Isem,Isem.arrow (Isem.arrow Isem),Isem.arrow (Isem.arrow Isem),Isem.arrow Isem,
    (Nsem.arrow Isem).arrow Isem]

theorem rootContextDenote : ContextDenote rootTypes primitiveContext rootSpecies := by
  exact .cons (.var rfl) (.cons (.var rfl)
    (.cons (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))
    (.cons (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))
    (.cons (.arr (.var rfl) (.var rfl))
    (.cons (.arr (.arr (rootCN rootTypes) (.var rfl)) (.var rfl)) .nil)))))

theorem rootI : Denote rootTypes I ⟨.star,Isem⟩ := .var rfl

theorem rootRealized (tail : List Value) : RealizingEnv rootTypes (.plus::tail) := by
  intro i X h
  cases i with
  | zero =>
    simp [rootTypes] at h
    subst X
    exact ⟨.plus,rfl,⟨ground,rfl,rfl,groundStable⟩⟩
  | succ i => simp [rootTypes] at h

theorem Irefl {a : Value} (h : Isem.sourceOK a) : Isem.rel a a := by
  obtain ⟨A,ha⟩ := h
  exact ⟨A,A,ha,ha,⟨RelationalEmbedding.id A⟩⟩

theorem plusPartialOK (a : Value) (ha : Isem.sourceOK a) :
    (Isem.arrow Isem).sourceOK (.plusLeft a) := by
  intro b hb
  obtain ⟨A,ma⟩ := ha
  obtain ⟨B,mb⟩ := hb
  exact ⟨_,.plusLeft _ _,_,.add ma mb⟩

theorem plusOK : (Isem.arrow (Isem.arrow Isem)).sourceOK .plus := by
  intro a ha
  exact ⟨_,.plus _,plusPartialOK a ha⟩

theorem plusRelated : (Isem.arrow (Isem.arrow Isem)).rel .plus .plus := by
  refine ⟨plusOK,plusOK,?_⟩
  intro a c ac
  refine ⟨_,_,.plus _,.plus _,plusPartialOK a (ground.source_of_rel ac),
    plusPartialOK c (ground.target_of_rel ac),?_⟩
  intro b d bd
  obtain ⟨A,C,ma,mc,⟨e⟩⟩ := ac
  obtain ⟨B,D,mb,md,⟨f⟩⟩ := bd
  exact ⟨_,_,.plusLeft _ _,.plusLeft _ _,_,_,.add ma mb,.add mc md,
    ⟨RelationalOrder.additionMap e f⟩⟩

theorem timesPartialOK (a : Value) (ha : Isem.sourceOK a) :
    (Isem.arrow Isem).sourceOK (.timesLeft a) := by
  intro b hb
  obtain ⟨A,ma⟩ := ha
  obtain ⟨B,mb⟩ := hb
  exact ⟨_,.timesLeft _ _,_,.product ma mb⟩

theorem timesOK : (Isem.arrow (Isem.arrow Isem)).sourceOK .times := by
  intro a ha
  exact ⟨_,.times _,timesPartialOK a ha⟩

theorem timesRelated : (Isem.arrow (Isem.arrow Isem)).rel .times .times := by
  refine ⟨timesOK,timesOK,?_⟩
  intro a c ac
  refine ⟨_,_,.times _,.times _,timesPartialOK a (ground.source_of_rel ac),
    timesPartialOK c (ground.target_of_rel ac),?_⟩
  intro b d bd
  obtain ⟨A,C,ma,mc,⟨e⟩⟩ := ac
  obtain ⟨B,D,mb,md,⟨f⟩⟩ := bd
  exact ⟨_,_,.timesLeft _ _,.timesLeft _ _,_,_,.product ma mb,.product mc md,
    ⟨RelationalOrder.multiplicationMap e f⟩⟩

theorem powerOK : (Isem.arrow Isem).sourceOK .power := by
  intro a ha
  obtain ⟨A,ma⟩ := ha
  exact ⟨_,.power _,_,.exp ma⟩

theorem powerRelated : (Isem.arrow Isem).rel .power .power := by
  refine ⟨powerOK,powerOK,?_⟩
  intro a b ab
  obtain ⟨A,B,ha,hb,⟨e⟩⟩ := ab
  exact ⟨_,_,.power _,.power _,_,_,.exp ha,.exp hb,⟨RelationalOrder.exponentMap e⟩⟩

def numeralSpec (n : Nat) : Value := .closure (.lam (.var 0) (iterateBody n)) []
def numeralStep (n : Nat) (f : Value) : Value := .closure (iterateBody n) [f]

theorem numeralSpecialize (n : Nat) : Specialize (numeral n) (numeralSpec n) :=
  .poly (.lam _ _ _)

theorem numeralStepRun (n : Nat) (f : Value) :
    Apply (numeralSpec n) f (numeralStep n f) := .closure (.lam _ _ _)

theorem iterateSource {S : Species} {f x : Value} (hf : (S.arrow S).sourceOK f)
    (hx : S.sourceOK x) (n : Nat) :
    ∃ y, Eval (iterateBody n) [x,f] y ∧ S.sourceOK y := by
  induction n with
  | zero => exact ⟨x,.var rfl,hx⟩
  | succ n ih =>
    obtain ⟨a,ha,oka⟩ := ih
    obtain ⟨b,hb,okb⟩ := hf a oka
    exact ⟨b,.app (.var rfl) ha hb,okb⟩

theorem iterateTarget {S : Species} {f x : Value} (hf : (S.arrow S).targetOK f)
    (hx : S.targetOK x) (n : Nat) :
    ∃ y, Eval (iterateBody n) [x,f] y ∧ S.targetOK y := by
  induction n with
  | zero => exact ⟨x,.var rfl,hx⟩
  | succ n ih =>
    obtain ⟨a,ha,oka⟩ := ih
    obtain ⟨b,hb,okb⟩ := hf a oka
    exact ⟨b,.app (.var rfl) ha hb,okb⟩

theorem iterateRelated {S : Species} {f g x y : Value} (hf : (S.arrow S).rel f g)
    (hx : S.rel x y) (n : Nat) :
    ∃ a b, Eval (iterateBody n) [x,f] a ∧ Eval (iterateBody n) [y,g] b ∧ S.rel a b := by
  induction n with
  | zero => exact ⟨x,y,.var rfl,.var rfl,hx⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,hab⟩ := ih
    obtain ⟨c,d,hc,hd,ok⟩ := hf.2.2 a b hab
    exact ⟨c,d,.app (.var rfl) ha hc,.app (.var rfl) hb hd,ok⟩

theorem numeralSpecSource (S : Species) (n : Nat) :
    (CBody S).sourceOK (numeralSpec n) := by
  intro f hf
  refine ⟨_,numeralStepRun _ _,?_⟩
  intro x hx
  obtain ⟨y,hy,ok⟩ := iterateSource hf hx n
  exact ⟨y,.closure hy,ok⟩

theorem numeralSpecTarget (S : Species) (n : Nat) :
    (CBody S).targetOK (numeralSpec n) := by
  intro f hf
  refine ⟨_,numeralStepRun _ _,?_⟩
  intro x hx
  obtain ⟨y,hy,ok⟩ := iterateTarget hf hx n
  exact ⟨y,.closure hy,ok⟩

theorem numeralSpecRelated (S : Species) (n : Nat) :
    (CBody S).rel (numeralSpec n) (numeralSpec n) := by
  refine ⟨numeralSpecSource _ _,numeralSpecTarget _ _,?_⟩
  intro f g hf
  refine ⟨_,_,numeralStepRun _ _,numeralStepRun _ _,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,ok⟩ := iterateSource hf.1 hx n
    exact ⟨y,.closure hy,ok⟩
  · intro x hx
    obtain ⟨y,hy,ok⟩ := iterateTarget hf.2.1 hx n
    exact ⟨y,.closure hy,ok⟩
  · intro x y hxy
    obtain ⟨a,b,ha,hb,ok⟩ := iterateRelated hf hxy n
    exact ⟨a,b,.closure ha,.closure hb,ok⟩

def numeralLift (n : Nat) (e : List Value) : Value :=
  .poly (.lam (dict .star (.var 0)) (.spec (.var 1) (.var 0))) (numeral n::e)

def numeralLiftSpec (n : Nat) (e : List Value) : Value :=
  .closure (.spec (.var 1) (.var 0)) (numeral n::e)

theorem numeralLiftEval (n : Nat) (e : List Value) :
    Eval (numLift (.var 0)) (numeral n::e) (numeralLift n e) := .gen _ _ _

theorem numeralLiftSpecialize (n : Nat) (e : List Value) :
    Specialize (numeralLift n e) (numeralLiftSpec n e) := .poly (.lam _ _ _)

theorem numeralLiftApply (n : Nat) (e : List Value) (d : Value) :
    Apply (numeralLiftSpec n e) d (numeralSpec n) :=
  .closure (.spec (.var rfl) (numeralSpecialize n))

theorem numeralSource (n : Nat) : Nsem.sourceOK (numeral n) :=
  fun x=>⟨_,numeralSpecialize n,numeralSpecSource x.val.1 n⟩

theorem numeralLiftTarget (n : Nat) (e : List Value) : Nsem.targetOK (numeralLift n e) :=
  fun x=>⟨_,_,numeralLiftSpecialize n e,numeralLiftApply n e x.val.2,numeralSpecTarget x.val.1 n⟩

theorem numeralLiftRelated (n : Nat) (e : List Value) : Nsem.rel (numeral n) (numeralLift n e) :=
  ⟨numeralSource n,numeralLiftTarget n e,
    fun x=>⟨_,_,_,numeralSpecialize n,numeralLiftSpecialize n e,numeralLiftApply n e x.val.2,
      numeralSpecRelated x.val.1 n⟩⟩

def rootSumPotential : Value :=
  .closure (.app (.var 6) (.lam CN (.app (.var 1) (numLift (.var 0))))) primitiveEnv

def sumIndexer (p : Value) : Value :=
  .closure (.app (.var 1) (numLift (.var 0))) (p::primitiveEnv)

theorem rootSumPotentialEval : Eval sumPotential primitiveEnv rootSumPotential := .lam _ _ _

theorem sumPotentialRun (p : Value) : Apply rootSumPotential p (.indexed (sumIndexer p)) :=
  .closure (.app (.var rfl) (.lam _ _ _) (.sum _))

theorem indexerRun {p r : Value} {n : Nat}
    (h : Apply p (numeralLift n (p::primitiveEnv)) r) :
    Apply (sumIndexer p) (numeral n) r :=
  .closure (.app (.var rfl) (numeralLiftEval n _) h)

theorem sumSource : ((Nsem.arrow Isem).arrow Isem).sourceOK .sum := by
  intro f hf
  have h := fun n=>hf (numeral n) (numeralSource n)
  let v : Nat→Value := fun n=>Classical.choose (h n)
  have hr : ∀ n, Apply f (numeral n) (v n) := fun n=>(Classical.choose_spec (h n)).1
  have ok : ∀ n, ∃ A, Meaning (v n) A := fun n=>(Classical.choose_spec (h n)).2
  exact ⟨_,.sum _,_,.indexed hr (fun n=>Classical.choose_spec (ok n))⟩

theorem sumTarget : ((Nsem.arrow Isem).arrow Isem).targetOK rootSumPotential := by
  intro p hp
  have h := fun n=>hp (numeralLift n (p::primitiveEnv)) (numeralLiftTarget n _)
  let v : Nat→Value := fun n=>Classical.choose (h n)
  have hr : ∀ n, Apply (sumIndexer p) (numeral n) (v n) :=
    fun n=>indexerRun (Classical.choose_spec (h n)).1
  have ok : ∀ n, ∃ A, Meaning (v n) A := fun n=>(Classical.choose_spec (h n)).2
  exact ⟨_,sumPotentialRun p,_,.indexed hr (fun n=>Classical.choose_spec (ok n))⟩

theorem sumRelated : ((Nsem.arrow Isem).arrow Isem).rel .sum rootSumPotential := by
  refine ⟨sumSource,sumTarget,?_⟩
  intro f p h
  have hs := fun n=>h.2.2 (numeral n) (numeralLift n (p::primitiveEnv)) (numeralLiftRelated n _)
  let a := fun n=>Classical.choose (hs n)
  let b := fun n=>Classical.choose (Classical.choose_spec (hs n))
  have ev : ∀ n, Apply f (numeral n) (a n) := fun n=>(Classical.choose_spec (Classical.choose_spec (hs n))).1
  have ev' : ∀ n, Apply (sumIndexer p) (numeral n) (b n) :=
    fun n=>indexerRun (Classical.choose_spec (Classical.choose_spec (hs n))).2.1
  have hr : ∀ n, Isem.rel (a n) (b n) := fun n=>(Classical.choose_spec (Classical.choose_spec (hs n))).2.2
  let A := fun n=>Classical.choose (hr n)
  let B := fun n=>Classical.choose (Classical.choose_spec (hr n))
  have ma : ∀ n, Meaning (a n) (A n) := fun n=>(Classical.choose_spec (Classical.choose_spec (hr n))).1
  have mb : ∀ n, Meaning (b n) (B n) := fun n=>(Classical.choose_spec (Classical.choose_spec (hr n))).2.1
  let em := fun n=>Classical.choice (Classical.choose_spec (Classical.choose_spec (hr n))).2.2
  exact ⟨_,_,.sum _,sumPotentialRun p,_,_,.indexed ev ma,.indexed ev' mb,
    ⟨RelationalOrder.indexedMap (fun i=>em i.down)⟩⟩

def rootPotentialEnv : List Value := [.zero,.one,.plus,.times,.power,rootSumPotential]

theorem rootRelated : RelatedContext rootSpecies primitiveEnv rootPotentialEnv :=
  .cons (Irefl ⟨_,.zero⟩) (.cons (Irefl ⟨_,.one⟩)
    (.cons plusRelated (.cons timesRelated (.cons powerRelated (.cons sumRelated .nil)))))

#print axioms rootRelated
#print axioms sumRelated
#print axioms numeralLiftRelated
#print axioms plusRelated
#print axioms timesRelated
end NativeLongAsk.OrderSemantic