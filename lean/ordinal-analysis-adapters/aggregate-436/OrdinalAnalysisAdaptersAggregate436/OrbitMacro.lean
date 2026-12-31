import OrdinalAnalysisAdaptersAggregate436.Evaluator
import OrderGradedTyping
import OrdinalAnalysisAdaptersAggregate436.PureFormationTree
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrderGradedTyping OrderPotential OrdinalAnalysis

/-- The paper's fair orbit is a genuine macro of the independently
verified indexed-order-sum grammar. Context order is s,f,p,+,1,Sum. -/
def orbitContext (S I : Ty) : List Ty :=
  [S,.arr S S,.arr S I,.arr I (.arr I I),I,.arr (.arr CN I) I]

def orbitTermBody (S : Ty) : Term :=
  .app (.app (.var 4)
    (.app (.var 3) (.app (.app (.spec (.var 0) S) (.var 2)) (.var 1)))) (.var 5)

def orbitMacro (S : Ty) : Term := .app (.var 5) (.lam CN (orbitTermBody S))

theorem orbitMacroTyped {g : Nat} {Δ : List Kind} {S I : Ty}
    (hS : Graded g Δ S .star) (hI : Graded g Δ I .star) :
    GTyped g Δ (orbitContext S I) (orbitMacro S) I := by
  let hN:=cnGraded g Δ
  let C:=CN::orbitContext S I
  have hn : GTyped g Δ C (.var 0) CN:=.var rfl hN
  have hs : GTyped g Δ C (.var 1) S:=.var rfl hS
  have hf : GTyped g Δ C (.var 2) (.arr S S):=.var rfl (.arr hS hS)
  have hp : GTyped g Δ C (.var 3) (.arr S I):=.var rfl (.arr hS hI)
  have ha : GTyped g Δ C (.var 4) (.arr I (.arr I I)):=.var rfl (.arr hI (.arr hI hI))
  have ho : GTyped g Δ C (.var 5) I:=.var rfl hI
  have ht : GTyped g Δ C (.spec (.var 0) S) (.arr (.arr S S) (.arr S S)) :=
    .spec hn hS
  exact .app (.var rfl (.arr (.arr hN hI) hI)) (.lam hN (.app (.app ha (.app hp (.app (.app ht hf) hs))) ho))

def orbitGenerator (S : Ty) (s f p : Value) : Value :=
  .closure (orbitTermBody S) [s,f,p,.plus,.one,.sum]

theorem orbitMacroEval (S : Ty) (s f p : Value) :
    Eval (orbitMacro S) [s,f,p,.plus,.one,.sum] (.indexed (orbitGenerator S s f p)) :=
  .app (.var rfl) (.lam _ _ _) (.sum _)

theorem pureIterationEval (f s : Value) (v : Nat→Value)
    (hz:v 0=s) (h : ∀ n,Apply f (v n) (v (n+1))) (n : Nat) :
    Eval (NativeLongAsk.iterateBody n) [s,f] (v n) := by
  induction n with
  | zero=>exact .var (by simp [hz])
  | succ n ih=>exact .app (.var rfl) ih (h n)

theorem orbitGeneratorApply (S : Ty) (s f p : Value) (v w : Nat→Value)
    (hz:v 0=s) (hf : ∀ n,Apply f (v n) (v (n+1)))
    (hp : ∀ n,Apply p (v n) (w n)) (n : Nat) :
    Apply (orbitGenerator S s f p) (numeral n) (.add (w n) .one) := by
  apply Run.closure
  have hn : Eval (.var 0) (numeral n::[s,f,p,.plus,.one,.sum]) (numeral n):=.var rfl
  have hspec : Run (.spec (numeral n)) (.closure (.lam (.var 0) (NativeLongAsk.iterateBody n)) []) :=
    .poly (.lam _ _ _)
  have h1 : Eval (.spec (.var 0) S) (numeral n::[s,f,p,.plus,.one,.sum])
      (.closure (.lam (.var 0) (NativeLongAsk.iterateBody n)) []) := .spec hn hspec
  have h2 : Eval (.app (.spec (.var 0) S) (.var 2)) (numeral n::[s,f,p,.plus,.one,.sum])
      (.closure (NativeLongAsk.iterateBody n) [f]) :=
    .app h1 (.var rfl) (.closure (.lam _ _ _))
  have h3 : Eval (.app (.app (.spec (.var 0) S) (.var 2)) (.var 1))
      (numeral n::[s,f,p,.plus,.one,.sum]) (v n) :=
    .app h2 (.var rfl) (.closure (pureIterationEval f s v hz hf n))
  exact .app (.app (.var rfl) (.app (.var rfl) h3 (hp n)) (.plus _)) (.var rfl) (.plusLeft _ _)

theorem orbitMacroMeaning (S : Ty) (s f p : Value) (v w : Nat→Value)
    (A : Nat→RelationalOrder.{0})
    (hz:v 0=s) (hf : ∀ n,Apply f (v n) (v (n+1)))
    (hp : ∀ n,Apply p (v n) (w n)) (hm : ∀ n,Meaning (w n) (A n)) :
    Meaning (.indexed (orbitGenerator S s f p))
      (RelationalOrder.indexedSum RelationalOrder.natural
        (fun n=>RelationalOrder.addition (A n.down) RelationalOrder.singleton)) :=
  .indexed (orbitGeneratorApply S s f p v w hz hf hp) (fun n=>.add (hm n) .one)

open OrderFormation

theorem orbitMacroPure (S : Ty) : Pure (orbitMacro S) :=
  .app (.var _) (.lam (.app (.app (.var _) (.app (.var _)
    (.app (.app (.spec (.var _)) (.var _)) (.var _)))) (.var _)))

theorem orbitMacroFormation {g : Nat} {Δ : List Kind} {S I : Ty}
    (hc : ContextOK g Δ) (hS : Graded g Δ S .star) (hI : Graded g Δ I .star) :
    TreeRep g ⟨Δ,orbitContext S I,I⟩ (orbitMacro S) := by
  apply pureGradedTree (orbitMacroTyped hS hI) (orbitMacroPure _) hc
  intro i a e
  have h := List.mem_of_getElem? e
  simp [orbitContext] at h
  rcases h with h|h|h|h|h|h
  · subst a; exact hS
  · subst a; exact .arr hS hS
  · subst a; exact .arr hS hI
  · subst a; exact .arr hI (.arr hI hI)
  · subst a; exact hI
  · subst a; exact .arr (.arr (cnGraded _ _) hI) hI

#print axioms orbitMacroFormation
#print axioms orbitMacroTyped
#print axioms orbitMacroEval
#print axioms orbitGeneratorApply
#print axioms orbitMacroMeaning
end NativeLongAsk.OrderSemantic
