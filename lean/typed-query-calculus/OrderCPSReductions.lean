import OrderCPSSubstitution
set_option autoImplicit false
namespace NativeLongAsk.OrderCPS
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape
open NativeLongAsk.OrderTraversalShape.S

theorem subVarRen (t : Shape) (r : Nat→Nat) :
    t.sub (fun i=>Shape.var (r i))=t.ren r := by
  rw [←subRen,subId]

/-- The pure target continuation passed to the source function. -/
def argumentCont (x k : Shape) : Shape :=
  .lam (.app (x.ren (·+1))
    (.lam (.app (.app (.var 1) (.var 0)) (k.ren (·+2)))))

def invokeCont (f k : Shape) : Shape :=
  .lam (.app (.app (f.ren (·+1)) (.var 0)) (k.ren (·+1)))

def specializationCont (k : Shape) : Shape :=
  .lam (.app (.spec (.var 0)) (k.ren (·+1)))

theorem sReturnApply (v k : Shape) (hk : S.Value k) :
    S.Step (.app (sReturn v) k) none (.app k v) := by
  have h : plug (.app (.var 0) (v.ren (·+1))) k = .app k v := by
    simp [plug,Shape.sub,subRen,subId]
  exact h ▸ S.Step.beta hk

theorem sApplyEnter (f x k : Shape) (hk : S.Value k) :
    S.Step (.app (sApply f x) k) none (.app f (argumentCont x k)) := by
  have h : plug (.app (f.ren (·+1))
    (.lam (.app (x.ren (·+2)) (.lam (.app (.app (.var 1) (.var 0)) (.var 2)))))) k
      = .app f (argumentCont x k) := by
    simp [plug,Shape.sub,subRen,subVarRen,subId,argumentCont,Shape.upSub,Shape.ren,renComp,Nat.add_assoc]
  exact h ▸ S.Step.beta hk

theorem argumentContApply (x k f : Shape) (hf : S.Value f) :
    S.Step (.app (argumentCont x k) f) none (.app x (invokeCont f k)) := by
  have h : plug (.app (x.ren (·+1))
    (.lam (.app (.app (.var 1) (.var 0)) (k.ren (·+2))))) f
      = .app x (invokeCont f k) := by
    simp [plug,Shape.sub,subRen,subVarRen,subId,invokeCont,Shape.upSub,Shape.ren]
  exact h ▸ S.Step.beta hf

theorem invokeContApply (f k x : Shape) (hx : S.Value x) :
    S.Step (.app (invokeCont f k) x) none (.app (.app f x) k) := by
  have h : plug (.app (.app (f.ren (·+1)) (.var 0)) (k.ren (·+1))) x = .app (.app f x) k := by
    simp [plug,Shape.sub,subRen,subId]
  exact h ▸ S.Step.beta hx

theorem sSpecEnter (f k : Shape) (hk : S.Value k) :
    S.Step (.app (sSpec f) k) none (.app f (specializationCont k)) := by
  have h : plug (.app (f.ren (·+1)) (.lam (.app (.spec (.var 0)) (.var 1)))) k
      = .app f (specializationCont k) := by
    simp [plug,Shape.sub,subRen,subId,specializationCont,Shape.upSub]
  exact h ▸ S.Step.beta hk

theorem specializationContApply (f k : Shape) (hf : S.Value f) :
    S.Step (.app (specializationCont k) f) none (.app (.spec f) k) := by
  have h : plug (.app (.spec (.var 0)) (k.ren (·+1))) f = .app (.spec f) k := by
    simp [plug,Shape.sub,subRen,subId]
  exact h ▸ S.Step.beta hf

def compileValueShape (o p s : Nat) : Shape → Shape
  | .lam b=>.lam (compileShape (o+1) (p+1) (s+1) b)
  | .gen b=>.gen (compileShape o p s b)
  | _=>.var 0

theorem compileValue (o p s : Nat) {a : Shape} (ha : S.Value a) :
    compileShape o p s a=sReturn (compileValueShape o p s a) := by cases ha <;> rfl

theorem compileValueIsValue (o p s : Nat) {a : Shape} (ha : S.Value a) :
    S.Value (compileValueShape o p s a) := by cases ha <;> constructor

theorem compileBetaPlug (o p s : Nat) (b a : Shape) (ha : S.Value a) :
    plug (compileShape (o+1) (p+1) (s+1) b) (compileValueShape o p s a)=
      compileShape o p s (plug b a) := by
  apply compileShapeSub
  · intro i
    cases i with
    | zero => exact compileValue o p s ha
    | succ i => rfl
  · rfl
  · rfl
  · rfl

/-- Each source β step becomes an exact finite sequence of pure
administrative β steps under the given value continuation. -/
theorem compiledBetaSilent (o p s : Nat) (b a k : Shape) (ha : S.Value a) (hk : S.Value k) :
    S.Silent (.app (compileShape o p s (.app (.lam b) a)) k)
      (.app (compileShape o p s (plug b a)) k) := by
  let f := compileValueShape o p s (.lam b)
  let x := compileValueShape o p s a
  have hf : S.Value f := compileValueIsValue _ _ _ (.lam _)
  have hx : S.Value x := compileValueIsValue _ _ _ ha
  rw [show compileShape o p s (.app (.lam b) a)=sApply (sReturn f) (sReturn x) from by
    simp [compileShape,compileValue o p s ha,f,x,compileValueShape]]
  refine .next (sApplyEnter _ _ _ hk) (.next (sReturnApply _ _ (.lam _)) ?_)
  refine .next (argumentContApply _ _ _ hf) (.next (sReturnApply _ _ (.lam _)) ?_)
  refine .next (invokeContApply _ _ _ hx) ?_
  change S.Silent (.app (.app (.lam (compileShape (o+1) (p+1) (s+1) b)) x) k) _
  rw [←compileBetaPlug o p s b a ha]
  exact .next (.appL (.beta hx)) (.refl _)

theorem compiledTypeBetaSilent (o p s : Nat) (b k : Shape) (hk : S.Value k) :
    S.Silent (.app (compileShape o p s (.spec (.gen b))) k) (.app (compileShape o p s b) k) := by
  change S.Silent (.app (sSpec (sReturn (.gen (compileShape o p s b)))) k) _
  exact .next (sSpecEnter _ _ hk) (.next (sReturnApply _ _ (.lam _))
    (.next (specializationContApply _ _ (.gen _))
      (.next (.appL (.typeBeta _)) (.refl _))))

/-- The exact erased target continuation used by the query builder.
Its branch callback retains the dynamic Church numeral construction. -/
def queryCont (o p s k : Shape) : Shape :=
  .lam (.app (.app (p.ren (·+1))
    (.app (s.ren (·+1)) (.lam (.app (.app (.var 1) sNumeralValue) (k.ren (·+2))))))
    (o.ren (·+1)))

theorem sAskEnter (f o p s k : Shape) (hk : S.Value k) :
    S.Step (.app (sAsk f o p s) k) none (.app f (queryCont o p s k)) := by
  have hNum := subClosed sNumeralClosed (Shape.upSub (Shape.upSub (fun | 0=>k | i+1=>Shape.var i))) (by
    intro i hi
    have h : i=0 := by omega
    subst i
    rfl)
  have h : plug (.app (f.ren (·+1))
    (.lam (.app (.app (p.ren (·+2))
      (.app (s.ren (·+2)) (.lam (.app (.app (.var 1) sNumeralValue) (.var 2))))) (o.ren (·+2))))) k
      = .app f (queryCont o p s k) := by
    simp only [plug,Shape.sub,subRen,queryCont]
    simp [Shape.upSub,Shape.ren,subVarRen,subId,renComp,Nat.add_assoc]
    exact hNum
  exact h ▸ S.Step.beta hk

/-- Pure administrative joinability for an arbitrary source silent
step. An application/selection context is compiled as its actual
continuation, not an extra context evaluator. -/
theorem compiledSilentJoinAux {t u : Shape} {label : Option Nat} (h : S.Step t label u) (hn : label=none) (o p s : Nat)
    (k : Shape) (hk : S.Value k) :
    ∃ z,S.Silent (.app (compileShape o p s t) k) z ∧
         S.Silent (.app (compileShape o p s u) k) z := by
  induction h generalizing k with
  | beta ha => exact ⟨_,compiledBetaSilent _ _ _ _ _ _ ha hk,.refl _⟩
  | typeBeta b=>exact ⟨_,compiledTypeBetaSilent _ _ _ b _ hk,.refl _⟩
  | reply n hv=>contradiction
  | @appL f a f' _ h ih =>
    obtain ⟨z,hf,hg⟩ := ih hn (argumentCont (compileShape o p s a) k) (.lam _)
    exact ⟨z,.next (sApplyEnter _ _ _ hk) hf,.next (sApplyEnter _ _ _ hk) hg⟩
  | @appR f a a' _ hf h ih =>
    let fv := compileValueShape o p s f
    have hv : S.Value fv := compileValueIsValue _ _ _ hf
    obtain ⟨z,ha,hb⟩ := ih hn (invokeCont fv k) (.lam _)
    have e := compileValue o p s hf
    simp only [compileShape,e]
    exact ⟨z,.next (sApplyEnter _ _ _ hk) (.next (sReturnApply _ _ (.lam _))
      (.next (argumentContApply _ _ _ hv) ha)),.next (sApplyEnter _ _ _ hk)
        (.next (sReturnApply _ _ (.lam _)) (.next (argumentContApply _ _ _ hv) hb))⟩
  | @spec f f' _ h ih =>
    obtain ⟨z,hf,hg⟩ := ih hn (specializationCont k) (.lam _)
    exact ⟨z,.next (sSpecEnter _ _ hk) hf,.next (sSpecEnter _ _ hk) hg⟩
  | @ask f f' _ h ih =>
    obtain ⟨z,hf,hg⟩ := ih hn (queryCont (.var o) (.var p) (.var s) k) (.lam _)
    exact ⟨z,.next (sAskEnter _ _ _ _ _ hk) hf,.next (sAskEnter _ _ _ _ _ hk) hg⟩

theorem compiledSilentJoin {t u : Shape} (h : S.Step t none u) (o p s : Nat)
    (k : Shape) (hk : S.Value k) :
    ∃ z,S.Silent (.app (compileShape o p s t) k) z ∧
         S.Silent (.app (compileShape o p s u) k) z :=
  compiledSilentJoinAux h rfl o p s k hk

theorem eraseSelected {t u : Term} {o : Option Nat} (h : NativeLongAsk.Selected t o u) :
    S.Step (shape t) o (shape u) := by
  induction h with
  | @beta a b x hv =>
    have h : shape (NativeLongAsk.Term.plug b x)=plug (shape b) (shape x) := by
      rw [NativeLongAsk.Term.plug,shapeSub,plug]
      congr
      funext i;cases i <;> rfl
    rw [h]
    exact .beta (by cases hv <;> constructor)
  | typeBeta _ b A =>
    rw [shapeTyPlug]
    exact .typeBeta _
  | reply n hf=>exact .reply n (by cases hf <;> constructor)
  | appL _ ih=>exact .appL ih
  | appR hf _ ih=>exact .appR (by cases hf <;> constructor) ih
  | spec _ ih=>exact .spec ih
  | ask _ ih=>exact .ask ih

#print axioms compiledSilentJoin
#print axioms eraseSelected

#print axioms compiledBetaSilent
#print axioms compiledTypeBetaSilent
end NativeLongAsk.OrderCPS