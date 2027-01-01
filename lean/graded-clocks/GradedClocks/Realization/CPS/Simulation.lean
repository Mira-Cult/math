import GradedClocks.Realization.CPS.Administration
import GradedClocks.Realization.CPS.Source
namespace Aperture.Pure.LazyCPS
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
local infixl:65 " ⊙ " => T.app

/-- Actual source closure images under the canonical continuation
translation. A raw reply has the marked numeral's three successive
value phases: delayed universal, function, partial iterator. -/
def bImage : BValue→T
  | .free i=>.var i
  | .clos b ρ=>closure b (fun i=>bImage (ρ i))
  | .poly b ρ=>universal b (fun i=>bImage (ρ i))
  | .num n=>numericV (church n)
  | .numBody n=>numericF (church n)
  | .iter n f=>numericG (church n) (bImage f)

def bEnv (ρ : Nat→BValue) : Env := bImage∘ρ
theorem bEnvExtend (ρ : Nat→BValue) (v : BValue) :
    bEnv (bExtend v ρ)=extend (bImage v) (bEnv ρ) := by
  funext i
  cases i <;> rfl

theorem simulate {g : Nat→Nat} {t : S} {ρ : Nat→BValue} {q r : Nat} {v : BValue}
    (h : BEval g t ρ q v r) :
    ∀ k, Trace g (code t (bEnv ρ) k) q (k ⊙ bImage v) r := by
  apply BEval.rec
    (motive_1:=fun t ρ q v r _=>∀ k, Trace g (code t (bEnv ρ) k) q (k⊙bImage v) r)
    (motive_2:=fun f a q v r _=>∀ k, Trace g (bImage f⊙bImage a⊙k) q (k⊙bImage v) r)
    (motive_3:=fun f q v r _=>∀ k, Trace g (bImage f⊙k) q (k⊙bImage v) r)
    (motive_4:=fun f n x q v r _=>∀ k, Trace g (chainC n (bImage f) k⊙bImage x) q (k⊙bImage v) r)
    _ _ _ _ _ _ _ _ _ _ _ _ _ h
  · intros; exact .refl _ _
  · intros; exact .refl _ _
  · intros; exact .refl _ _
  · intro ρ q k
    exact drawTrace g k q
  · intro f a ρ q r s z u v w hf ha hc ihf iha ihc k
    exact (ihf (argK a (bEnv ρ) k)).trans
      ((argTrace a (bEnv ρ) k (bImage u) r).trans
        ((iha (callK (bImage u) k)).trans
          ((callTrace (bImage u) (bImage v) k s).trans (ihc k))))
  · intro b ρ q r s u v hb ho ihb iho k
    cases b with
    | var i =>
      cases hb
      exact iho k
    | lam | app | gen | spec | draw =>
      exact (ihb (openK k)).trans ((openTrace (bImage u) k r).trans (iho k))
  · intro b ρ a q v r h ih k
    exact (closureTrace b (bEnv ρ) (bImage a) k q).trans (by rw [←bEnvExtend]; exact ih k)
  · intro n f q k
    exact numericApplyTrace (church n) (bImage f) k q
  · intro n f x q v r h ih k
    exact (numericIterTrace n (bImage f) (bImage x) k q).trans (ih k)
  · intro b ρ q v r h ih k
    exact (universalTrace b (bEnv ρ) k q).trans (ih k)
  · intro n q k
    exact numericOpenTrace (church n) k q
  · intro f x q k
    exact .refl _ _
  · intro f n x y v q r s ha hi iha ihi k
    exact (chainStepTrace n (bImage f) (bImage x) k q).trans
      ((iha (chainC n (bImage f) k)).trans (ihi k))

/-- Exact reply consumption of the pure CPS seed for any finite
terminating CBV execution. This is enough to identify its full
well-founded query tree when pure observation exists. -/
theorem simulateSeed {g : Nat→Nat} {t : S} {q r : Nat} {v : BValue}
    (h : BEval g t BValue.free q v r) :
    Trace g (code t T.var (.lam .z)) q .z r := by
  have hh := simulate h (.lam .z)
  exact hh.trans (.beta .beta)

#print axioms simulate
#print axioms simulateSeed
end Aperture.Pure.LazyCPS
