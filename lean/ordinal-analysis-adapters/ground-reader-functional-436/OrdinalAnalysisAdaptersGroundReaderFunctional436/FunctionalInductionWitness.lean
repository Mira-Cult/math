import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalInductionStrategy
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalUniversalIntro
/-! Abstract the explicit scalar course and bounded first-failure
challenge over the premise witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2
@[reducible] def indInnerShape (p : Form) := implShape (indStepShape p) (indGoalShape p)

def indInnerF {Γ p} (d : SigmaBridge (.nat::Γ) p) (b : Pack Γ (shape p).witness) :
    Pack Γ ((indGoalShape p).witness.map (arrows (indStepShape p).witness)) :=
  let W:=(indStepShape p).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  Pack.abstract W Γ (goalOut (d.rename r.under) (Pack.args W Γ) (b.rename r))

def indInnerG {Γ p} (d : SigmaBridge (.nat::Γ) p) (b : Pack Γ (shape p).witness) :
    Pack Γ ((indStepShape p).counter.map (arrows (indInnerShape p).counter)) :=
  let W:=(indStepShape p).witness
  let C:=(indGoalShape p).counter
  let r : Ren Γ (bindCtx (W++C) Γ):=liftRen (W++C) Γ
  let sy:=Pack.split W (Pack.args (W++C) Γ)
  Pack.abstract (W++C) Γ (stepRequest (d.rename r.under) sy.1 (b.rename r) (headPack sy.2))

def indInnerOut {Γ p} (d : SigmaBridge (.nat::Γ) p) (b : Pack Γ (shape p).witness) :
    Pack Γ (indInnerShape p).witness := (indInnerF d b).append (indInnerG d b)

def indOuterF {Γ p} (d : SigmaBridge (.nat::Γ) p) :
    Pack Γ ((indInnerShape p).witness.map (arrows (shape p).witness)) :=
  let W:=(shape p).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  Pack.abstract W Γ (indInnerOut (d.rename r.under) (Pack.args W Γ))

def indOuterG {Γ p} (d : SigmaBridge (.nat::Γ) p) :
    Pack Γ ((shape p).counter.map (arrows (indFullShape p).counter)) :=
  let W:=(shape p).witness
  let C:=(indInnerShape p).counter
  let r : Ren Γ (bindCtx (W++C) Γ):=liftRen (W++C) Γ
  Pack.abstract (W++C) Γ (challengeAt (d.rename r.under) .zero (Pack.split W (Pack.args (W++C) Γ)).1)

def indWitness {Γ p} (d : SigmaBridge (.nat::Γ) p) : Pack Γ (indFullShape p).witness :=
  (indOuterF d).append (indOuterG d)

theorem stepRequestRename {Γ Δ p} (d : SigmaBridge (.nat::Γ) p) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (eq : ∀ {A} (i : Var Γ A),δ (r i)=ρ i)
    (s : Values (indStepShape p).witness) (b : Values (shape p).witness) (n : Nat) :
    stepRequestValue (d.rename r.under) s b f δ n=stepRequestValue d s b f ρ n := by
  have par : ∀ i : Nat, ∀ {T} (j : Var (.nat::Γ) T),
      (extendD (A:=.nat) δ i) (r.under j)=(extendD (A:=.nat) ρ i) j := by
    intro i T j
    cases j with
    | here=>rfl
    | there j=>exact eq j
  have check : courseCheck (d.rename r.under) s b f δ=courseCheck d s b f ρ := by
    funext i
    unfold courseCheck
    rw [courseRename d r f ρ δ eq, (d.rename_exact r.under f (extendD ρ i) (extendD δ i) (par i)).1]
  unfold stepRequestValue
  rw [check]
  let i:=previousIndex (courseCheck d s b f ρ) n
  change Values.cons (A:=.nat) i (((d.rename r.under).synthValue f (extendD δ i)
    (course (d.rename r.under) s b f δ i)).append _) = _
  unfold SigmaBridge.synthValue SigmaBridge.counter
  rw [courseRename d r f ρ δ eq, (d.rename_exact r.under f (extendD ρ i) (extendD δ i) (par i)).2.2.2,
    (d.rename_exact r.under f (extendD ρ (i+1)) (extendD δ (i+1)) (par (i+1))).2.2.1]
  rfl

#print axioms indWitness
#print axioms stepRequestRename
end Ground.Elementary.Functional
