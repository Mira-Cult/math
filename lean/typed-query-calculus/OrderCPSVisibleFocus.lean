import OrderCPSReductions
set_option autoImplicit false
namespace NativeLongAsk.OrderCPS
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape
open NativeLongAsk.OrderTraversalShape.S

/-- Explicit CPS focus of every visible source reply, including
left/right application, type application, and nested ask contexts.
The same continuation is used on both sides of the reply. -/
theorem compiledVisibleFocusAux {t u : Shape} {label : Option Nat} (h : S.Step t label u)
    (n : Nat) (hn : label=some n) (o p s : Nat) (k : Shape) (hk : S.Value k) :
    ∃ f K,S.Value f ∧ S.Value K ∧
      S.Silent (.app (compileShape o p s t) k)
        (.app (compileShape o p s (.ask f)) K) ∧
      S.Silent (.app (compileShape o p s u) k)
        (.app (compileShape o p s (.app f (num n))) K) := by
  induction h generalizing k with
  | beta ha=>contradiction
  | typeBeta b=>contradiction
  | @reply f m hf =>
    have e : m=n := Option.some.inj hn
    subst m
    exact ⟨f,k,hf,hk,.refl _, .refl _⟩
  | @appL f a f' _ h ih =>
    obtain ⟨F,K,hF,hK,ha,hb⟩ := ih hn (argumentCont (compileShape o p s a) k) (.lam _)
    exact ⟨F,K,hF,hK,.next (sApplyEnter _ _ _ hk) ha,.next (sApplyEnter _ _ _ hk) hb⟩
  | @appR f a a' _ hf h ih =>
    let fv := compileValueShape o p s f
    have hv : S.Value fv := compileValueIsValue _ _ _ hf
    obtain ⟨F,K,hF,hK,ha,hb⟩ := ih hn (invokeCont fv k) (.lam _)
    have e := compileValue o p s hf
    simp only [compileShape,e]
    exact ⟨F,K,hF,hK,
      .next (sApplyEnter _ _ _ hk) (.next (sReturnApply _ _ (.lam _)) (.next (argumentContApply _ _ _ hv) ha)),
      .next (sApplyEnter _ _ _ hk) (.next (sReturnApply _ _ (.lam _)) (.next (argumentContApply _ _ _ hv) hb))⟩
  | @spec f f' _ h ih =>
    obtain ⟨F,K,hF,hK,ha,hb⟩ := ih hn (specializationCont k) (.lam _)
    exact ⟨F,K,hF,hK,.next (sSpecEnter _ _ hk) ha,.next (sSpecEnter _ _ hk) hb⟩
  | @ask f f' _ h ih =>
    obtain ⟨F,K,hF,hK,ha,hb⟩ := ih hn (queryCont (.var o) (.var p) (.var s) k) (.lam _)
    exact ⟨F,K,hF,hK,.next (sAskEnter _ _ _ _ _ hk) ha,.next (sAskEnter _ _ _ _ _ hk) hb⟩

theorem compiledVisibleFocus {t u : Shape} {n : Nat} (h : S.Step t (some n) u)
    (o p s : Nat) (k : Shape) (hk : S.Value k) :
    ∃ f K,S.Value f ∧ S.Value K ∧
      S.Silent (.app (compileShape o p s t) k)
        (.app (compileShape o p s (.ask f)) K) ∧
      S.Silent (.app (compileShape o p s u) k)
        (.app (compileShape o p s (.app f (num n))) K) :=
  compiledVisibleFocusAux h n rfl o p s k hk

theorem queryFocusHead (o p s : Nat) (f K : Shape) (hf : S.Value f) (hK : S.Value K) :
    S.Silent (.app (compileShape o p s (.ask f)) K)
      (.app (queryCont (.var o) (.var p) (.var s) K) (compileValueShape o p s f)) := by
  rw [show compileShape o p s (.ask f)=sAsk (sReturn (compileValueShape o p s f)) (.var o) (.var p) (.var s) by simp [compileShape,compileValue o p s hf]]
  exact .next (sAskEnter _ _ _ _ _ hK) (.next (sReturnApply _ _ (.lam _)) (.refl _))

theorem replyFocusHead (o p s n : Nat) (f K : Shape) (hf : S.Value f) (hK : S.Value K) :
    S.Silent (.app (compileShape o p s (.app f (num n))) K)
      (.app (.app (compileValueShape o p s f) (compileValueShape o p s (num n))) K) := by
  have hn : S.Value (num n) := .gen _
  have hvf := compileValueIsValue o p s hf
  have hvn := compileValueIsValue o p s hn
  rw [show compileShape o p s (.app f (num n))=sApply (sReturn (compileValueShape o p s f)) (sReturn (compileValueShape o p s (num n))) by simp [compileShape,compileValue o p s hf,compileValue o p s hn]]
  exact .next (sApplyEnter _ _ _ hK) (.next (sReturnApply _ _ (.lam _))
    (.next (argumentContApply _ _ _ hvf) (.next (sReturnApply _ _ (.lam _))
      (.next (invokeContApply _ _ _ hvn) (.refl _)))))

#print axioms compiledVisibleFocus
#print axioms queryFocusHead
#print axioms replyFocusHead
end NativeLongAsk.OrderCPS