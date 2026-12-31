import L2Logic.ACA0Context

/-! The Hilbert-Bernays-Löb/diagonal inference in the actual ACA0
derivation calculus, parameterized by a specified provability
predicate. The derivability conditions and diagonal equivalence
are supplied as actual source derivations, not semantic axioms. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2
variable {T : L2.Form→Prop}

theorem implicationTrans {p q r : L2.Form}
    (a : D T [] (.imp p q)) (b : D T [] (.imp q r)) :
    D T [] (.imp p r) := by
  apply introImp
  exact mp (weaken b (by simp)) (mp (weaken a (by simp)) (hyp (by simp)))

theorem implicationCommon {p q r : L2.Form}
    (a : D T [] (.imp p q)) (b : D T [] (.imp p (.imp q r))) :
    D T [] (.imp p r) := by
  apply introImp
  have h : D T [p] p := hyp (by simp)
  exact mp (mp (weaken b (by simp)) h) (mp (weaken a (by simp)) h)

/-- A named actual interpretation of provability in the original
object language. Distinct from an arithmetized checker verification. -/
structure DerivabilityConditions (T : L2.Form→Prop) (box : L2.Form→L2.Form) : Prop where
  necessitate : ∀ a, D T [] a → D T [] (box a)
  distribution : ∀ a b, D T [] (.imp (box (.imp a b)) (.imp (box a) (box b)))
  introspect : ∀ a, D T [] (.imp (box a) (box (box a)))
  diagonal : ∃ G,
    D T [] (.imp G (.imp (box G) L2.Form.bot)) ∧
    D T [] (.imp (.imp (box G) L2.Form.bot) G)

theorem secondIncompleteness {box : L2.Form→L2.Form}
    (H : DerivabilityConditions T box) (consistent : ¬D T [] L2.Form.bot)
    (C : L2.Form) (means : D T [] (.imp C (.imp (box L2.Form.bot) L2.Form.bot))) :
    ¬ D T [] C := by
  obtain ⟨G,g,fix⟩ := H.diagonal
  have a : D T [] (.imp (box G) (box (.imp (box G) L2.Form.bot))) :=
    mp (H.distribution _ _) (H.necessitate _ g)
  have b : D T [] (.imp (box G) (.imp (box (box G)) (box L2.Form.bot))) :=
    implicationTrans a (H.distribution _ _)
  have c : D T [] (.imp (box G) (box L2.Form.bot)) :=
    implicationCommon (H.introspect G) b
  intro hc
  have d : D T [] (.imp (box G) L2.Form.bot) := implicationTrans c (mp means hc)
  exact consistent (mp d (H.necessitate _ (mp fix d)))

#print axioms secondIncompleteness
end L2Logic.ACA0.Context
