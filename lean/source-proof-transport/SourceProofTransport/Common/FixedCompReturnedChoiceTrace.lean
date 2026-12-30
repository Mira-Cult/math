import SourceProofTransport.Common.FixedCompReturnedChoice

namespace Aperture.Tier.FixedCompReturnedChoice
open Aperture.Pure.Oracle (E Data Dialogue Eval Has Run initial)
open Aperture.Pure (extend)
open Aperture.Tier.Source.Comprehension

private theorem bindLeaf {ρ : OEnv} {f b : E} {v : Data} {d : Dialogue}
    (e : Eval (.run f ρ) (.leaf v))
    (k : Eval (.run b (extend v ρ)) d) : Eval (.run (.bind f b) ρ) d := by
  refine Eval.bind (k := fun _ => d) e ?_
  intro x hx
  cases hx
  exact k

def kComp : Data := .clos compClient initial
def srcEnv : OEnv := extend kComp initial
def pkg : Data := .clos packBody srcEnv
def cEnv : OEnv := extend pkg initial
def ki : Data := .clos indClient cEnv
def iEnv : OEnv := extend ki cEnv
def indData : Data := .clos (.lam (.lam (.recN 2 1 0))) iEnv
def e0 : OEnv := extend indData cEnv
def eqData : Data := .clos (.bind .zero (.call 1 0)) e0
def eE : OEnv := extend eqData e0
def left : Data := .clos (.lam (.call 1 2)) eE
def eL : OEnv := extend left eE
def right : Data := .clos (.lam (.call 0 2)) (extend eqData eL)
def eR : OEnv := extend right eL
def partialInd : Data := .clos (.lam (.recN 2 1 0)) (extend left iEnv)
def eP : OEnv := extend partialInd eR
def stepData : Data := .clos (.lam (.ret 3)) eP
def eS : OEnv := extend stepData eP
def readyInd : Data := .clos (.recN 2 1 0) (extend stepData (extend left iEnv))
def eI : OEnv := extend readyInd eS
def eZ : OEnv := extend (.num 0) eI
def reply (n : Nat) : OEnv := extend (.num n) eZ

def picked : Nat → Data
  | 0 => left
  | _+1 => right

theorem step_real_data (i : Nat) (old : Data) :
    Eval (.advance stepData i old) (.leaf right) := by
  refine Eval.advance (k := fun _ => .leaf right)
    (show Eval (.invoke stepData (.num i)) (.leaf (.clos (.ret 3) (extend (.num i) eP))) from
      .beta .lam) ?_
  intro f hf
  cases hf
  exact .beta .ret

theorem real_iterations (n : Nat) : Eval (.iter left stepData n) (.leaf (picked n)) := by
  induction n with
  | zero => exact .base
  | succ n h =>
    refine Eval.step (k := fun _ => .leaf right) h ?_
    intro old result
    cases result
    exact step_real_data n (picked n)

def cb (n : Nat) (w : Data) : Data := .clos (.lam (.lam point)) (extend w (reply n))
def pEnv (n : Nat) (w : Data) : OEnv := extend (cb n w) srcEnv

theorem reads_original (n : Nat) (w : Data) : (extend (cb n w) (extend w (reply n))) 11 = pkg := rfl

theorem original_pack_code :
    packBody = deliver (.lam (Source.Stabilize.step
      (Source.Stabilize.step Source.Stabilize.bottom))) Zero.make (attests .nat) := rfl

def st (n : Nat) (w : Data) : Data :=
  .clos (Source.Stabilize.step (Source.Stabilize.step Source.Stabilize.bottom)) (pEnv n w)
def se (n : Nat) (w : Data) : OEnv := extend (st n w) (pEnv n w)
def gd (n : Nat) (w : Data) : Data := .clos Zero.guardBody (extend (st n w) (se n w))
def de (n : Nat) (w : Data) : OEnv := extend (gd n w) (se n w)
def cert (n : Nat) (w : Data) : Data := .clos Source.twins (de n w)
def ce' (n : Nat) (w : Data) : OEnv := extend (cert n w) (de n w)
def partSt (n : Nat) (w : Data) : Data :=
  .clos (.lam point) (extend (st n w) (extend w (reply n)))
def partGd (n : Nat) (w : Data) : Data :=
  .clos point (extend (gd n w) (extend (st n w) (extend w (reply n))))

def pt (n : Nat) (w : Data) : OEnv :=
  extend (cert n w) (extend (gd n w) (extend (st n w) (extend w (reply n))))
def twinsEnv (n : Nat) (w : Data) : OEnv := extend (.num n) (de n w)
def twin (n : Nat) (w : Data) : Data := .clos (.ret 0) (twinsEnv n w)
def pair (n : Nat) (w : Data) : Data :=
  .clos (Source.AndIntro.pairBody 0 0) (extend (twin n w) (twinsEnv n w))
def pairK (n : Nat) (w : Data) : Data := .clos (.lam pointBranch) (extend (pair n w) (pt n w))
def outK (n : Nat) (w : Data) : Data :=
  .clos pointBranch (extend (twin n w) (extend (pair n w) (pt n w)))
def fields (n : Nat) (w : Data) : OEnv :=
  extend (twin n w) (extend (twin n w) (extend (pair n w) (pt n w)))
def observed (n : Nat) (w : Data) : OEnv := extend w (extend w (fields n w))

structure Delivered (n : Nat) (w : Data) : Type where
  certCall : Eval (.invoke (cert n w) (.num n)) (.leaf (pair n w))
  selectedOut : Eval (.invoke (pairK n w) (twin n w)) (.leaf (outK n w))
  inCall : Eval (.run (.call 0 6) (fields n w)) (.leaf w)
  outCall : Eval (.run (.call 2 0) (extend w (fields n w))) (.leaf w)

def authentic (n : Nat) (w : Data) : Delivered n w :=
  ⟨.beta (bindLeaf .lam .lam),.beta .lam,.call (.beta .ret),.call (.beta .ret)⟩

/-- The point observer is deliberately parametric over the outcome of the
actual returned proof application, not a branch on n. -/
theorem actual_package (n : Nat) (w : Data) (d : Delivered n w) {b : Nat}
    (choice : Eval (.run observeChoice (observed n w)) (.leaf (.num b))) :
    Eval (.invoke pkg (cb n w)) (.leaf (.num b)) := by
  unfold pkg
  rw [original_pack_code]
  apply Eval.beta
  unfold deliver
  apply bindLeaf (v := st n w) .lam
  apply bindLeaf (v := gd n w)
  · unfold Zero.make
    exact bindLeaf .lam (.call (.beta .lam))
  apply bindLeaf (v := cert n w) .lam
  apply bindLeaf (v := cb n w)
    (show Eval (.run (.ret 3) (ce' n w)) (.leaf (cb n w)) from .ret)
  apply bindLeaf (v := partSt n w) (.call (.beta .lam))
  apply bindLeaf (v := partGd n w) (.call (.beta .lam))
  apply Eval.call
  apply Eval.beta
  unfold point
  apply bindLeaf (v := pair n w) (.call d.certCall)
  apply bindLeaf (v := pairK n w) .lam
  apply Eval.call
  apply Eval.beta
  unfold Source.AndIntro.pairBody
  apply bindLeaf (v := outK n w) (.call d.selectedOut)
  apply Eval.call
  apply Eval.beta
  unfold pointBranch
  exact bindLeaf d.inCall (bindLeaf d.outCall choice)

def lObs (ρ : OEnv) : Data := .clos .zero ρ
def rObs (ρ : OEnv) : Data := .clos (.bind .zero (.succ 0)) ρ

theorem observed_left (n : Nat) :
    Eval (.run observeChoice (observed n left)) (.leaf (.num 0)) := by
  unfold observeChoice chooseLeft chooseRight
  apply bindLeaf (v := lObs (observed n left)) .lam
  apply bindLeaf (v := .clos (.call 1 2) (extend (lObs (observed n left)) eE))
    (.call (.beta .lam))
  apply bindLeaf Eval.lam
  exact .call (.beta (.call (.beta .zero)))

theorem observed_right (n : Nat) :
    Eval (.run observeChoice (observed n right)) (.leaf (.num 1)) := by
  unfold observeChoice chooseLeft chooseRight
  apply bindLeaf (v := lObs (observed n right)) .lam
  apply bindLeaf (v := .clos (.call 0 2) (extend (lObs (observed n right)) (extend eqData eL)))
    (.call (.beta .lam))
  apply bindLeaf Eval.lam
  exact .call (.beta (.call (.beta (bindLeaf .zero (.succ rfl)))))

def result : Nat → Nat
  | 0 => 0
  | _+1 => 1

theorem after_actual_reply (n : Nat) :
    Eval (.run after (reply n)) (.leaf (.num (result n))) := by
  unfold after
  apply bindLeaf (v := picked n)
  · exact .call (.beta (.recN rfl (real_iterations n)))
  apply bindLeaf (v := cb n (picked n)) .lam
  apply Eval.call
  cases n with
  | zero => exact actual_package _ _ (authentic _ _) (observed_left _)
  | succ n => exact actual_package _ _ (authentic _ _) (observed_right _)

def expected : Dialogue := .read 0 (fun n => .leaf (.num (result n)))

theorem actual_query : Eval (.run (.bind (.call 9 0) after) eZ) expected := by
  have q : Eval (.run (.call 9 0) eZ) (.read 0 (fun i => .leaf (.num i))) :=
    .call (Eval.read (i := 0))
  apply Eval.bind (k := fun x => match x with
    | .num n => .leaf (.num (result n))
    | _ => .leaf (.num 0)) q
  intro x has
  cases has with
  | @next _ _ i h =>
    cases h
    exact after_actual_reply i

theorem original : Eval (.run program initial) expected := by
  unfold program
  apply bindLeaf (v := kComp) .lam
  rw [exact_entries.1]
  apply bindLeaf (v := pkg) .lam
  apply Eval.call
  apply Eval.beta
  unfold compClient
  apply bindLeaf (v := ki) .lam
  rw [exact_entries.2]
  apply bindLeaf (v := indData) .lam
  apply Eval.call
  apply Eval.beta
  unfold indClient
  apply bindLeaf (v := eqData) .lam
  apply bindLeaf (v := left) .lam
  apply bindLeaf (v := right)
  · exact bindLeaf (show Eval (.run (.ret 1) eL) (.leaf eqData) from .ret) .lam
  apply bindLeaf (v := partialInd) (.call (.beta .lam))
  apply bindLeaf (v := stepData) .lam
  apply bindLeaf (v := readyInd) (.call (.beta .lam))
  apply bindLeaf .zero
  exact actual_query

def source : Aperture.Tier.Native.Ask.Source 0 := ⟨program,typed.typing⟩

theorem exact_dialogue : source.tree = .read 0 (fun n => .answer (result n)) :=
  Aperture.Pure.Oracle.resultInjective (source.evaluates.unique original)

/-- The SAME enclosing numeral n and compiled package differ in answer
only when the genuine returned proof changes. -/
theorem same_argument_different_proof (n : Nat) (g : Aperture.Descent.Stream) :
    Run g (.invoke pkg (cb n left)) (.num 0) ∧
    Run g (.invoke pkg (cb n right)) (.num 1) ∧
    ¬ Run g (.invoke pkg (cb n left)) (.num 1) ∧
    ¬ Run g (.invoke pkg (cb n right)) (.num 0) := by
  let l := (actual_package n left (authentic n left) (observed_left n)).runOn g
  let r := (actual_package n right (authentic n right) (observed_right n)).runOn g
  refine ⟨l,r,?_,?_⟩
  · intro wrong
    cases l.unique wrong
  · intro wrong
    cases r.unique wrong

#print axioms exact_dialogue
#print axioms same_argument_different_proof

end Aperture.Tier.FixedCompReturnedChoice
