import GradedClocks.Internal.ApertureTierAxioms
import GradedClocks.Internal.ApertureTierOracle

/-! Fixed original Stock Ind leaf, with an actual typed E receiver. One read
of address zero feeds the original recN; its checked descendant evaluation
makes exactly the stated step activations while retaining a single Eq proof
closure. This is an E semantic proof, not a stamped Raw launch transcript. -/
namespace Aperture.Tier.FixedInductionReturn
open Z3Source
open Aperture.Pure.Oracle (E Data Dialogue Job Eval Has initial)
open Aperture.Tier.Source (fn jt dual grade ty)

abbrev OEnv := Aperture.Pure.Oracle.Env
abbrev Ground := Ty.ground

def c : Ctx := Ctx.empty 2
def A : Fm := .eqN .zero .zero
def stock : Pf := .ind A
def stockStep : Pf := .allR .nat (.imp A A) ⟨[],[]⟩ (.impR (.id A))
def theta : Fm := indFormula A

theorem original_checked : infer c stock = some ⟨[],[theta]⟩ := by decide +kernel
theorem same_step_sequent: infer c stockStep = some ⟨[],[.all .nat (.imp A A)]⟩ := by decide +kernel

def compiled : Source.Proof c [] [theta] := Source.induction c A (by decide +kernel)

def P : Ty := ty A
def Fn : Ty := fn Ground Ground
def StepT : Ty := fn Ground (fn P P)

def stepTerm : E := .lam (.lam (.ret 0))
def consumerFinish : E := .bind (.lam (.ret 0)) (.call 1 0)
def afterReply : E := .bind (.call 2 0) consumerFinish

def client : E :=
  .bind Source.yes (.bind (.call 1 0)
    (.bind stepTerm (.bind (.call 1 0)
      (.bind .zero (.bind (.call 6 0) afterReply)))))

def frame : Source.Frame c :=
  ((Source.Frame.start 2).push Fn).push (dual theta)
def site : Source.Ports frame.types dual [theta] := .add 0 rfl .nil
def compiledEntry : E := compiled.term frame .nil site
def originalRun : E := .bind (.lam client) compiledEntry

theorem exact_compiler_leaf : compiledEntry = .bind Source.inductionTerm (.call 1 0) := rfl

open Aperture.Tier.Source.Tame (Check)

def stepTyped (γ) : Check 0 γ stepTerm StepT := .lam (.lam (.ret rfl))
def clientTyped : Check 0 [Fn] (.lam client) (dual theta) :=
  .lam (.bind (Source.yesTyped _) (.bind (.call (a := P) rfl rfl)
    (.bind (stepTyped _) (.bind (.call (a := StepT) rfl rfl)
      (.bind .zero (.bind (.call (a := Ground) rfl rfl)
        (.bind (.call (a := Ground) rfl rfl) (.bind (.lam (.ret rfl)) (.call (a := Fn) rfl rfl)))))))))

def originalTyped : Check 0 [Fn] originalRun Ground :=
  .bind clientTyped (compiled.typed frame .nil site)

private theorem bindLeaf {ρ : OEnv} {f b : E} {v : Data} {d : Dialogue}
    (e : Eval (.run f ρ) (.leaf v))
    (k : Eval (.run b (Aperture.Pure.extend v ρ)) d) : Eval (.run (.bind f b) ρ) d := by
  refine Eval.bind (k := fun _ => d) e ?_
  intro x hx
  cases hx
  exact k

def heldK : Data := .clos client initial
def launchEnv : OEnv := Aperture.Pure.extend heldK initial
def heldInd : Data := .clos (.lam (.lam (.recN 2 1 0))) launchEnv

def e₀ : OEnv := Aperture.Pure.extend heldInd initial
def heldBase : Data := .clos (.bind .zero (.call 1 0)) e₀
def e₁ : OEnv := Aperture.Pure.extend heldBase e₀
def partialI : Data := .clos (.lam (.recN 2 1 0)) (Aperture.Pure.extend heldBase launchEnv)
def e₂ : OEnv := Aperture.Pure.extend partialI e₁
def heldStep : Data := .clos (.lam (.ret 0)) e₂
def e₃ : OEnv := Aperture.Pure.extend heldStep e₂
def readyI : Data := .clos (.recN 2 1 0) (Aperture.Pure.extend heldStep (Aperture.Pure.extend heldBase launchEnv))
def e₄ : OEnv := Aperture.Pure.extend readyI e₃
def e₅ : OEnv := Aperture.Pure.extend (.num 0) e₄
def replyEnv (n : Nat) : OEnv := Aperture.Pure.extend (.num n) e₅

theorem exact_access (n : Nat) :
    e₅ 6 = .oracle ∧ e₅ 0 = .num 0 ∧
    replyEnv n 0 = .num n ∧ replyEnv n 2 = readyI := ⟨rfl,rfl,rfl,rfl⟩

/-- An actual step application at its current index and actual old Eq
proof argument. Its output is that same closure, not a fresh Eq proof. -/
structure StepReceipt (i : Nat) : Type where
  indexCall : Eval (.invoke heldStep (.num i)) (.leaf (.clos (.ret 0) (Aperture.Pure.extend (.num i) e₂)))
  applied : Eval (.invoke (.clos (.ret 0) (Aperture.Pure.extend (.num i) e₂)) heldBase) (.leaf heldBase)

def actualStep (i : Nat) : StepReceipt i := ⟨.beta .lam,.beta .ret⟩

theorem StepReceipt.advances {i} (t : StepReceipt i) :
    Eval (.advance heldStep i heldBase) (.leaf heldBase) := by
  apply Eval.advance (k := fun _ => .leaf heldBase) t.indexCall
  intro a h
  cases h
  exact t.applied

inductive Transcript : Nat → Type where
  | zero : Transcript 0
  | next {i : Nat} : Transcript i → StepReceipt i → Transcript (i+1)

def actualTranscript : (n : Nat) → Transcript n
  | 0 => .zero
  | n+1 => .next (actualTranscript n) (actualStep n)

def Transcript.indices {n : Nat} : Transcript n → List Nat
  | .zero => []
  | @Transcript.next i t _ => t.indices ++ [i]

theorem exact_step_order {n} (t : Transcript n) : t.indices = List.range n := by
  induction t with
  | zero => rfl
  | next prior step ih => simp [Transcript.indices,List.range_succ,ih]

theorem Transcript.evaluates {n} (t : Transcript n) :
    Eval (.iter heldBase heldStep n) (.leaf heldBase) := by
  induction t with
  | zero => exact .base
  | next b s ih =>
    refine Eval.step (k := fun _ => .leaf heldBase) ih ?_
    intro a ha
    cases ha
    exact s.advances

theorem afterActualReply (n : Nat) (t : Transcript n) :
    Eval (.run afterReply (replyEnv n)) (.leaf (.num 0)) := by
  apply bindLeaf (v := heldBase)
  · exact Eval.call (.beta (.recN rfl t.evaluates))
  · apply bindLeaf Eval.lam
    exact Eval.call (.beta (bindLeaf .zero (.call (.beta .ret))))

def expected : Dialogue := .read 0 (fun _ => .leaf (.num 0))

theorem receivedOnce :
    Eval (.run (.bind (.call 6 0) afterReply) e₅) expected := by
  have available : Eval (.run (.call 6 0) e₅) (.read 0 fun j => .leaf (.num j)) :=
    .call (Eval.read (i := 0))
  apply Eval.bind (k := fun _ => .leaf (.num 0)) available
  intro x h
  cases h with
  | @next _ _ j h =>
    cases h
    exact afterActualReply j (actualTranscript j)

theorem consumesActualOffer : Eval (.run client e₀) expected := by
  unfold client
  apply bindLeaf (v := heldBase) .lam
  apply bindLeaf (v := partialI) (.call (.beta .lam))
  apply bindLeaf (v := heldStep) .lam
  apply bindLeaf (v := readyI) (.call (.beta .lam))
  apply bindLeaf .zero
  exact receivedOnce

theorem actualSourceDialogue : Eval (.run originalRun initial) expected := by
  unfold originalRun
  apply bindLeaf (v := heldK) .lam
  rw [exact_compiler_leaf]
  exact bindLeaf (v := heldInd) .lam (.call (.beta consumesActualOffer))

def nativeSource : Aperture.Tier.Native.Ask.Source 0 := ⟨originalRun,originalTyped.typing⟩

def queryTree : Aperture.Addressed.Query := .read 0 (fun _ => .answer 0)

theorem exact_query_tree : nativeSource.tree = queryTree :=
  Aperture.Pure.Oracle.resultInjective
    (nativeSource.evaluates.unique actualSourceDialogue)

open Aperture.Pure.Oracle (Run)

def accepted (stream : Aperture.Descent.Stream) : Transcript (stream 0) :=
  actualTranscript (stream 0)

theorem stream_owns_exact_iterations (stream : Aperture.Descent.Stream) :
    Run stream (.run originalRun initial) (.num 0) ∧
    (accepted stream).indices = List.range (stream 0) ∧
    Run stream (.run afterReply (replyEnv (stream 0))) (.num 0) :=
  ⟨actualSourceDialogue.runOn stream,exact_step_order _,
    (afterActualReply (stream 0) (accepted stream)).runOn stream⟩

theorem distinct_dynamic_instantiations (stream : Aperture.Descent.Stream) :
    (accepted stream).indices.Nodup := by
  rw [exact_step_order]
  exact List.nodup_range

/-- A second actual evaluation of the same Eq code in a different frame.
Its signed formula and emitted body agree; its captured value does not. -/
def foilEnv : OEnv := Aperture.Pure.extend (.num 0) initial
def foilBase : Data := .clos (.bind .zero (.call 1 0)) foilEnv

theorem foilActual : Eval (.run Source.yes foilEnv) (.leaf foilBase) := .lam

theorem no_swapped_base (stream : Aperture.Descent.Stream) (i : Nat) :
    ¬ Run stream (.advance heldStep i heldBase) foilBase := by
  intro h
  have e := h.unique ((actualStep i).advances.runOn stream)
  have p := congrFun (Data.clos.inj e).2 0
  change Data.num 0 = heldInd at p
  cases p

/-- Same checked Stock formula and receiver type; a genuine reply of 2
selects two semantic StepReceipts at one original Ind occurrence. -/
theorem smaller_two_use :
    infer c stock = some ⟨[],[theta]⟩ ∧
    Eval (.run originalRun initial) expected ∧
    (actualTranscript 2).indices = [0,1] ∧
    Eval (.run afterReply (replyEnv 2)) (.leaf (.num 0)) :=
  ⟨original_checked,actualSourceDialogue,rfl,afterActualReply 2 (actualTranscript 2)⟩

end Aperture.Tier.FixedInductionReturn
#print axioms Aperture.Tier.FixedInductionReturn.originalTyped
#print axioms Aperture.Tier.FixedInductionReturn.actualSourceDialogue
#print axioms Aperture.Tier.FixedInductionReturn.smaller_two_use
#print axioms Aperture.Tier.FixedInductionReturn.exact_query_tree
#print axioms Aperture.Tier.FixedInductionReturn.stream_owns_exact_iterations
#print axioms Aperture.Tier.FixedInductionReturn.no_swapped_base
