import PRALogic.ProofAutomation

set_option autoImplicit false
namespace PRALogic.Tests.ProofAutomation
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Object.Automation
open Aperture.Bridge (PR)

/-- Exact primitive-recursion zero/successor constructor shapes from
PRALogic.Derives. Generated obligation lists are empty. -/
theorem recursionZero (A : Theory) (Γ : List Fm) {k : Nat}
    (b : PR k) (r : PR (k+2)) (v : Fin k → Tm) :
    Derives A Γ (.eq (.op (.recN b r) (push .zero v)) (.op b v)) := by
  pra_recipe (Recipe.recZero Γ b r v)

theorem recursionSucc (A : Theory) (Γ : List Fm) {k : Nat}
    (b : PR k) (r : PR (k+2)) (t : Tm) (v : Fin k → Tm) :
    Derives A Γ (.eq (.op (.recN b r) (push t.succ v))
      (.op r (push (.op (.recN b r) (push t v)) (push t v)))) := by
  pra_recipe (Recipe.recSucc Γ b r t v)

/-- Actual two-argument congruence constructor. No supplied conclusion
proof; the recipe automatically produces the two operand equalities. -/
theorem congruenceTwo (A : Theory) (f : PR 2) (a b c d : Tm) :
    Derives A [.eq a c,.eq b d] (.eq (.two f a b) (.two f c d)) := by
  change Derives A [.eq a c,.eq b d]
    (.eq (.op f (push a (push b Fin.elim0))) (.op f (push c (push d Fin.elim0))))
  pra_recipe (Recipe.congruence [.eq a c,.eq b d] f
    (push a (push b Fin.elim0)) (push c (push d Fin.elim0)))
  · exact Derives.hyp (by change Fm.eq a c ∈ [Fm.eq a c,Fm.eq b d]; simp)
  · exact Derives.hyp (by change Fm.eq b d ∈ [Fm.eq a c,Fm.eq b d]; simp)

/-- The exact original Protocol.checked object formula shape, not merely
a theorem about standard Nat. Only its original arbitrary-model local
start and step laws are supplied. The final object proof is assembled
by the actual induction and implication constructors. -/
theorem protocolClaimLiteral (p : Protocol) :
    protocolClaim p =
      .imp (.eq (.one p.check (.var 0)) (.succ .zero))
        (.eq (.three p.valid (.var 1) (.var 0)
          (.two p.cert (.var 1) (.var 0))) (.succ .zero)) := by
  have vec {k : Nat} (σ : Nat → Tm) (t : Tm) (v : Fin k → Tm) :
      (fun i => (push t v i).sub σ) = push (t.sub σ) (fun i => (v i).sub σ) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have empty (σ : Nat → Tm) : (fun i : Fin 0 => (Fin.elim0 i : Tm).sub σ) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  unfold protocolClaim protocolInput protocolMatrix Fm.plug Fm.sub Tm.three Tm.two Tm.succ Tm.one Tm.zero
  simp only [Tm.sub,vec,empty,extend]

theorem protocolFromLocal (p : Protocol)
    (locals : ∀ (M : Type) [Ops M] [Model M], ∀ x : M, p.Local x) :
    Derives plain [] (protocolClaim p) := by
  pra_recipe (protocolRecipe p)
  · pra_model M sat ν ctx
    have h := ctx (protocolInput p) (by simp)
    simp only [protocolInput,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at h
    rw [Fm.holdsPlug]
    simp only [protocolMatrix,Fm.holds,Tm.valThree,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,extend]
    rw [Protocol.certZ]
    exact (locals M _).start h
  · pra_model M sat ν ctx
    let k := Recipe.fresh [protocolInput p] (protocolMatrix p)
    have h := ctx (protocolInput p) (by simp)
    simp only [protocolInput,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at h
    have ih := ctx ((protocolMatrix p).plug (.var k)) (by simp [k])
    rw [Fm.holdsPlug] at ih ⊢
    simp only [protocolMatrix,Fm.holds,Tm.valThree,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,extend] at ih ⊢
    rw [Protocol.certS]
    exact (locals M _).step _ _ h ih

/-- Formula schema of the original StockSponsorPRARecodeFinal.descent,
with its actual PR descriptions supplied as syntax parameters rather
than importing the entire historical recoder closure. -/
def recodeInput (check : PR 1) : Fm := .eq (.one check (.var 0)) (.succ .zero)
def recodeOutput (image : PR 1) (certified literal : PR 2) : Fm :=
  .eq (.two literal
    (.one image (.two certified (.var 0) (.succ (.var 1))))
    (.one image (.two certified (.var 0) (.var 1)))) (.succ .zero)

theorem recodeFormula (check image : PR 1) (certified literal : PR 2)
    (step : ∀ (M : Type) [Ops M] [Model M] (p n : M),
      at1 check p = O →
        at2 literal (at1 image (at2 certified p (S n)))
          (at1 image (at2 certified p n)) = O) :
    Derives plain [] (.imp (recodeInput check) (recodeOutput image certified literal)) := by
  pra_recipe (Recipe.implication [] (recodeInput check) (recodeOutput image certified literal))
  pra_model M sat ν ctx
  have ok := ctx (recodeInput check) (by simp)
  simp only [recodeInput,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at ok
  unfold recodeOutput
  pra_read
  exact step M (ν 0) (ν 1) ok

/-- Formula schema of PRADerivation.Joint.conclusion: the two PR
compositions are left literal as inputs. The high-level conjunction
under the accepted predicate generates two independently typed goals. -/
def jointLeft (first : PR 1) (cmp : PR 3) (fixed : PR 2) : Fm :=
  .eq (.three cmp (.one first (.var 0)) (.two fixed (.succ (.var 1)) (.var 0))
    (.two fixed (.var 1) (.var 0))) (.succ .zero)
def jointRight (literal all : PR 2) : Fm :=
  .eq (.two literal (.two all (.succ (.var 1)) (.var 0))
    (.two all (.var 1) (.var 0))) (.succ .zero)
def jointRecipe (check first : PR 1) (cmp : PR 3) (fixed literal all : PR 2) :
    Recipe ⟨[],.imp (recodeInput check) ((jointLeft first cmp fixed).conj (jointRight literal all))⟩ :=
  Recipe.introWith (Recipe.conjunction [recodeInput check]
    (jointLeft first cmp fixed) (jointRight literal all))

theorem jointGoals (check first : PR 1) (cmp : PR 3) (fixed literal all : PR 2) :
    (jointRecipe check first cmp fixed literal all).obligations =
      [⟨[recodeInput check],jointLeft first cmp fixed⟩,
       ⟨[recodeInput check],jointRight literal all⟩] := rfl

theorem jointFormula (check first : PR 1) (cmp : PR 3) (fixed literal all : PR 2)
    (left : ∀ (M : Type) [Ops M] [Model M] (p n : M),
      at1 check p = O → at3 cmp (at1 first p) (at2 fixed (S n) p) (at2 fixed n p) = O)
    (right : ∀ (M : Type) [Ops M] [Model M] (p n : M),
      at1 check p = O → at2 literal (at2 all (S n) p) (at2 all n p) = O) :
    Derives plain [] (.imp (recodeInput check) ((jointLeft first cmp fixed).conj (jointRight literal all))) := by
  pra_recipe (jointRecipe check first cmp fixed literal all)
  · pra_model M sat ν ctx
    have ok := ctx (recodeInput check) (by simp)
    simp only [recodeInput,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at ok
    unfold jointLeft
    pra_read
    exact left M (ν 0) (ν 1) ok
  · pra_model M sat ν ctx
    have ok := ctx (recodeInput check) (by simp)
    simp only [recodeInput,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at ok
    unfold jointRight
    pra_read
    exact right M (ν 0) (ν 1) ok

#print axioms recursionZero
#print axioms recursionSucc
#print axioms congruenceTwo
#print axioms protocolClaimLiteral
#print axioms protocolGoals
#print axioms protocolFromLocal
#print axioms recodeFormula
#print axioms jointGoals
#print axioms jointFormula
end PRALogic.Tests.ProofAutomation

