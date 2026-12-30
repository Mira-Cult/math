import SourceProofTransport.Common.FixedInductionCapturedComp

namespace Aperture.Tier.FixedInductionCapturedComp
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

def outerK : Data := .clos compClient initial
def outerEnv : OEnv := extend outerK initial
def originalPackage : Data := .clos compBody outerEnv

def compEnv : OEnv := extend originalPackage initial
def indK : Data := .clos indClient compEnv
def indCarry : OEnv := extend indK compEnv
def heldInd : Data := .clos (.lam (.lam (.recN 2 1 0))) indCarry
def e0 : OEnv := extend heldInd compEnv
def oldEq : Data := .clos (.bind .zero (.call 1 0)) e0
def e1 : OEnv := extend oldEq e0
def partialInd : Data := .clos (.lam (.recN 2 1 0)) (extend oldEq indCarry)
def e2 : OEnv := extend partialInd e1
def heldStep : Data := .clos (.lam stepBody) e2
def e3 : OEnv := extend heldStep e2
def readyInd : Data := .clos (.recN 2 1 0) (extend heldStep (extend oldEq indCarry))
def e4 : OEnv := extend readyInd e3
def e5 : OEnv := extend (.num 0) e4
def replyEnv (n : Nat) : OEnv := extend (.num n) e5
def indexedStep (i : Nat) : Data := .clos stepBody (extend (.num i) e2)

def stepEnv (i : Nat) : OEnv := extend oldEq (extend (.num i) e2)
def pointK (i : Nat) : Data := .clos (.lam (.lam point)) (stepEnv i)
def giveEnv (i : Nat) : OEnv := extend (pointK i) outerEnv

theorem step_reads_original (i : Nat) : (extend (pointK i) (stepEnv i)) 6 = originalPackage := rfl

theorem exact_comp_body : compBody =
    deliver (.lam Source.Stabilize.join) Zero.make (attests .nat) := rfl

def heldSt (i : Nat) : Data := .clos Source.Stabilize.join (giveEnv i)
def stEnv (i : Nat) : OEnv := extend (heldSt i) (giveEnv i)
def heldGd (i : Nat) : Data := .clos Zero.guardBody (extend (heldSt i) (stEnv i))
def gdEnv (i : Nat) : OEnv := extend (heldGd i) (stEnv i)
def heldCert (i : Nat) : Data := .clos Source.twins (gdEnv i)
def certEnv (i : Nat) : OEnv := extend (heldCert i) (gdEnv i)

def gotSt (i : Nat) : Data := .clos (.lam point) (extend (heldSt i) (stepEnv i))
def gotGd (i : Nat) : Data := .clos point (extend (heldGd i) (extend (heldSt i) (stepEnv i)))
def pointEnv (i : Nat) : OEnv := extend (heldCert i)
  (extend (heldGd i) (extend (heldSt i) (stepEnv i)))

def stI (i : Nat) : Data :=
  .clos (.lam (.bind (.lam (.call 0 1)) (.call 2 0))) (extend (.num i) (giveEnv i))
def gdIEnv (i : Nat) : OEnv := extend (.num i) (extend (heldSt i) (stEnv i))
def gdI (i : Nat) : Data := .clos (.lam (.lam Zero.guardPair)) (gdIEnv i)
def gdII (i : Nat) : Data := .clos (.lam Zero.guardPair) (extend (.num i) (gdIEnv i))
def gdProof (i : Nat) : Data :=
  .clos Zero.guardPair (extend oldEq (extend (.num i) (gdIEnv i)))
def twinEnv (i : Nat) : OEnv := extend (.num i) (gdEnv i)
def twin (i : Nat) : Data := .clos (.ret 0) (twinEnv i)
def certPair (i : Nat) : Data :=
  .clos (Source.AndIntro.pairBody 0 0) (extend (twin i) (twinEnv i))
def pointFields (i : Nat) : OEnv :=
  extend (certPair i) (extend (gdProof i) (extend (gdII i) (extend (gdI i) (extend (stI i) (pointEnv i)))))
def pairConsumer (i : Nat) : Data := .clos (.lam pointBody) (pointFields i)
def haveOut (i : Nat) : Data := .clos pointBody (extend (twin i) (pointFields i))
def pointBodyEnv (i : Nat) : OEnv := extend (twin i) (extend (twin i) (pointFields i))

/-- All call objects/returns are part of the typed semantic derivation.
The twin projections intentionally have equal closures at the canonical
instantiation, while their fixed lexical use sites remain different. -/
structure Methods (i : Nat) : Type where
  st : Eval (.invoke (heldSt i) (.num i)) (.leaf (stI i))
  gdFirst : Eval (.invoke (heldGd i) (.num i)) (.leaf (gdI i))
  gdSecond : Eval (.invoke (gdI i) (.num i)) (.leaf (gdII i))
  gdAtEq : Eval (.invoke (gdII i) oldEq) (.leaf (gdProof i))
  cert : Eval (.invoke (heldCert i) (.num i)) (.leaf (certPair i))
  exposeOut : Eval (.invoke (pairConsumer i) (twin i)) (.leaf (haveOut i))
  useIn : Eval (.run (.call 0 10) (pointBodyEnv i)) (.leaf oldEq)
  useOut : Eval (.run (.call 2 0) (extend oldEq (pointBodyEnv i))) (.leaf oldEq)

def methods (i : Nat) : Methods i :=
  ⟨.beta .lam,.beta .lam,.beta .lam,.beta .lam,
    .beta (bindLeaf .lam .lam),.beta .lam,.call (.beta .ret),.call (.beta .ret)⟩

theorem pointReads (i : Nat) (p : Methods i) :
    Eval (.run point (pointEnv i)) (.leaf (.num i)) := by
  unfold point
  apply bindLeaf (v := stI i) (.call p.st)
  apply bindLeaf (v := gdI i) (.call p.gdFirst)
  apply bindLeaf (v := gdII i) (.call p.gdSecond)
  apply bindLeaf (v := gdProof i) (.call p.gdAtEq)
  apply bindLeaf (v := certPair i) (.call p.cert)
  apply bindLeaf (v := pairConsumer i) .lam
  apply Eval.call
  apply Eval.beta
  unfold Source.AndIntro.pairBody
  apply bindLeaf (v := haveOut i) (.call p.exposeOut)
  apply Eval.call
  apply Eval.beta
  unfold pointBody
  apply bindLeaf (v := oldEq) p.useIn
  apply bindLeaf (v := oldEq) p.useOut
  apply bindLeaf Eval.lam
  exact Eval.call (.beta (bindLeaf .zero (.call (.beta .ret))))

theorem packageCall (i : Nat) (p : Methods i) :
    Eval (.invoke originalPackage (pointK i)) (.leaf (.num i)) := by
  unfold originalPackage
  rw [exact_comp_body]
  apply Eval.beta
  unfold deliver
  apply bindLeaf (v := heldSt i) .lam
  apply bindLeaf (v := heldGd i)
  · unfold Zero.make
    exact bindLeaf .lam (.call (.beta .lam))
  apply bindLeaf (v := heldCert i) .lam
  apply bindLeaf (v := pointK i)
    (show Eval (.run (.ret 3) (certEnv i)) (.leaf (pointK i)) from .ret)
  apply bindLeaf (v := gotSt i) (.call (.beta .lam))
  apply bindLeaf (v := gotGd i) (.call (.beta .lam))
  exact .call (.beta (pointReads i p))

structure StepReceipt (i : Nat) : Type where
  fields : Methods i
  opened : Eval (.run (.call 6 0) (extend (pointK i) (stepEnv i))) (.leaf (.num i))
  applied : Eval (.invoke (indexedStep i) oldEq) (.leaf oldEq)

def actualStep (i : Nat) : StepReceipt i := by
  let p := methods i
  have h : Eval (.run (.call 6 0) (extend (pointK i) (stepEnv i))) (.leaf (.num i)) :=
    .call (packageCall i p)
  refine ⟨p,h,.beta ?_⟩
  unfold stepBody
  exact bindLeaf .lam (bindLeaf h .ret)

theorem StepReceipt.advances {i : Nat} (p : StepReceipt i) :
    Eval (.advance heldStep i oldEq) (.leaf oldEq) := by
  refine Eval.advance (k := fun _ => .leaf oldEq)
    (show Eval (.invoke heldStep (.num i)) (.leaf (indexedStep i)) from .beta .lam) ?_
  intro f hf
  cases hf
  exact p.applied

inductive Transcript : Nat → Type where
  | zero : Transcript 0
  | next {i : Nat} : Transcript i → StepReceipt i → Transcript (i+1)

def actual : (n : Nat) → Transcript n
  | 0 => .zero
  | n+1 => .next (actual n) (actualStep n)

def Transcript.indices {n : Nat} : Transcript n → List Nat
  | .zero => []
  | @Transcript.next i t _ => t.indices ++ [i]

theorem exact_indices {n : Nat} (t : Transcript n) : t.indices = List.range n := by
  induction t with
  | zero => rfl
  | next prior step ih => simp [Transcript.indices,List.range_succ,ih]

theorem Transcript.evaluates {n : Nat} (t : Transcript n) :
    Eval (.iter oldEq heldStep n) (.leaf oldEq) := by
  induction t with
  | zero => exact .base
  | next prior p ih =>
    refine Eval.step (k := fun _ => .leaf oldEq) ih ?_
    intro a ha
    cases ha
    exact p.advances

theorem after_reply (n : Nat) (t : Transcript n) :
    Eval (.run afterReply (replyEnv n)) (.leaf (.num 0)) := by
  apply bindLeaf (v := oldEq)
  · exact Eval.call (.beta (.recN rfl t.evaluates))
  · apply bindLeaf Eval.lam
    exact Eval.call (.beta (bindLeaf .zero (.call (.beta .ret))))

def expected : Dialogue := .read 0 (fun _ => .leaf (.num 0))

theorem receives_n : Eval (.run (.bind (.call 7 0) afterReply) e5) expected := by
  have h : Eval (.run (.call 7 0) e5) (.read 0 (fun i => .leaf (.num i))) :=
    .call (Eval.read (i := 0))
  apply Eval.bind (k := fun _ => .leaf (.num 0)) h
  intro x hx
  cases hx with
  | @next _ _ i hx =>
    cases hx
    exact after_reply i (actual i)

theorem consumes_ind : Eval (.run indClient e0) expected := by
  unfold indClient
  apply bindLeaf (v := oldEq) .lam
  apply bindLeaf (v := partialInd) (.call (.beta .lam))
  apply bindLeaf (v := heldStep) .lam
  apply bindLeaf (v := readyInd) (.call (.beta .lam))
  apply bindLeaf .zero
  exact receives_n

theorem original : Eval (.run originalRun initial) expected := by
  unfold originalRun
  apply bindLeaf (v := outerK) .lam
  rw [exact_comp_entry]
  apply bindLeaf (v := originalPackage) .lam
  apply Eval.call
  apply Eval.beta
  unfold compClient
  apply bindLeaf (v := indK) .lam
  rw [exact_ind_entry]
  exact bindLeaf (v := heldInd) .lam (.call (.beta consumes_ind))

def source : Aperture.Tier.Native.Ask.Source 0 := ⟨originalRun,originalTyped.typing⟩
theorem exact_query_tree : source.tree = .read 0 (fun _ => .answer 0) :=
  Aperture.Pure.Oracle.resultInjective
    (Eval.unique (Aperture.Tier.Native.Ask.Source.evaluates source) original)

/-- The same formula/type and same lambda at a different iteration cannot
supply the current selected cert closure. -/
theorem wrong_iteration (i j : Nat) (ne : i ≠ j) (g : Aperture.Descent.Stream) :
    ¬ Run g (.invoke (heldCert i) (.num i)) (certPair j) := by
  intro h
  have eq := h.unique ((methods i).cert.runOn g)
  have cap := congrFun (Data.clos.inj eq).2 1
  change Data.num j = Data.num i at cap
  exact ne (Data.num.inj cap).symm

theorem all_replies (g : Aperture.Descent.Stream) :
    Run g (.run originalRun initial) (.num 0) ∧
    (actual (g 0)).indices = List.range (g 0) ∧
    (∀ i, i < g 0 → (extend (pointK i) (stepEnv i)) 6 = originalPackage ∧
      Eval (.advance heldStep i oldEq) (.leaf oldEq)) :=
  ⟨original.runOn g,exact_indices _,fun i _ => ⟨step_reads_original i,(actualStep i).advances⟩⟩

end Aperture.Tier.FixedInductionCapturedComp
