import GradedClocks.Internal.ApertureDialogue

namespace Aperture.Pure.Oracle
open Online
variable {st : Online.State} {op : Handler} {h z a : Data} {n : Nat} {t : Dialogue}

def Advance (st : Online.State) (op : Handler) (h : Data) (n : Nat) (a : Data) (t : Dialogue) :=
  ∀ (ρ : Locals), Rel st op h (ρ 5) → Num n (ρ 1) →
    ∀ v, Rel st op a v → Calls (.clos advanceBody ρ) v (Impl st op t)

inductive Walk (st : Online.State) (op : Handler) (z h : Data) : Nat → Dialogue → Prop where
  | base : Walk st op z h 0 (.leaf z)
  | step {n t k} : Walk st op z h n t →
      (∀ a, Has a t → Advance st op h n a (k a)) →
      Walk st op z h (n+1) (join t k)

def Packed (st : Online.State) (op : Handler) (i : Nat) (t : Dialogue) (w : Value) :=
  ∀ (Q : Online.Pred) f, Arrow (Num i) (Arrow (Impl st op t) Q) f → Calls w f Q

def Inv (st : Online.State) (op : Handler) (z h : Data) (i : Nat) (w : Value) :=
  ∀ s, Walk st op z h i s → Packed st op i s w

theorem pairOK (ρ : Locals) : Yields pairK ρ
    (Arrow (Num n) (Arrow (Impl st op t) (Packed st op n t))) := by
  apply lam
  intro i hi k r post
  apply Runs.beta
  apply Runs.lam
  apply post
  intro p hp l s cont
  apply Runs.beta
  apply Runs.lam
  apply cont
  intro Q f hf j u finish
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply Runs.var
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hf i hi
  intro g hg
  exact .arg (.var (.fn (hg p hp _ _ finish)))

theorem stepOK {ρ : Locals} (hh : Rel st op h (ρ 1)) (z : Data) :
    Yields stepK ρ (fun f => ∀ i, Arrow (Inv st op z h i) (Inv st op z h (i+1)) f) := by
  apply lam
  intro i w hw l s cont
  apply Runs.beta
  apply Runs.lam
  apply cont
  intro u walk Q f hf j r finish
  cases walk with
  | @step _ prev k old more =>
    apply Runs.beta
    apply Runs.app
    apply Runs.var
    apply Runs.arg
    apply Runs.lam
    apply Runs.fn
    refine hw prev old Q _ ?_ _ _ finish
    intro v hv l' s' cont'
    apply Runs.beta
    apply Runs.lam
    apply cont'
    intro p hp l'' s'' cont''
    let σ := extend p (extend v (extend f (extend w ρ)))
    apply Runs.beta
    apply Runs.app
    apply Runs.app
    apply Runs.var
    apply Runs.arg
    apply Runs.app
    apply succOK
    intro inc hi
    apply Runs.arg
    apply Runs.var
    apply Runs.fn
    apply hi i v hv
    intro x hx
    apply Runs.fn
    apply hf x hx
    intro g hg
    apply Runs.arg
    have adv : Yields advance σ (After st op prev k) := by
      apply lam
      intro a ha y hy
      exact more a ha σ hh hv y hy
    apply seqOK (var (ρ := σ) (i := 0) (P := Impl st op prev) hp) adv
    intro y hy
    exact .fn (hg y hy _ _ cont'')

theorem iterateOK {ρ : Locals} (hz : Rel st op z (ρ 2)) (hh : Rel st op h (ρ 1))
    (hn : Num n (ρ 0)) (walk : Walk st op z h n t) :
    Yields (.app (.app (.app (.var 0) stepK)
      (.app (.app pairK Online.zero) (.app pureK (.var 2)))) (.lam (.lam (.var 0)))) ρ
      (Impl st op t) := by
  have init : Yields (.app (.app pairK Online.zero) (.app pureK (.var 2))) ρ
      (Inv st op z h 0) := by
    intro l r cont
    apply app (app (pairOK (t := .leaf z) (st := st) (op := op) ρ) (zeroOK ρ))
      (returning (var (i := 2) hz))
    intro w hw
    apply cont
    intro u hu
    cases hu
    exact hw
  intro k u post
  apply Runs.app
  apply Runs.app
  apply Runs.app
  apply Runs.var
  apply Runs.arg
  apply stepOK hh z
  intro f hf
  apply Runs.fn
  apply hn (Inv st op z h) f hf
  intro g hg
  apply Runs.arg
  apply init
  intro w hw
  apply Runs.fn
  apply hg w hw
  intro y hy
  apply Runs.arg
  apply Runs.lam
  apply Runs.fn
  refine hy t walk _ _ ?_ _ _ post
  intro i _ l r cont
  apply Runs.beta
  apply Runs.lam
  apply cont
  intro v hv j s finish
  exact .beta (.var (finish v hv))

theorem recOK {ρ : Locals} {i j l} (hz : Rel st op z (ρ i)) (hh : Rel st op h (ρ j))
    (hn : Num n (ρ l)) (walk : Walk st op z h n t) :
    Yields (compile (.recN i j l)) ρ (Impl st op t) := by
  intro k r post
  apply Runs.app
  apply Runs.app
  apply Runs.app
  apply Runs.lam
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply Runs.beta
  apply Runs.lam
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply Runs.beta
  apply Runs.lam
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply Runs.beta
  exact iterateOK (ρ := extend (ρ l) (extend (ρ j) (extend (ρ i) ρ))) hz hh hn walk _ _ post

end Aperture.Pure.Oracle
