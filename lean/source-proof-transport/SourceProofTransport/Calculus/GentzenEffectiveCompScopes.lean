import SourceProofTransport.Calculus.GentzenEffectiveScriptPR

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Effective
open Aperture.Pure.Oracle (E Data Job Eval Dialogue initial follow)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)
open Aperture.Tier.Native.Ask (Check)
open Aperture.Tier.FixedCompReturnedChoice.Repeated

/-- Gen/Spec for this generated callback is type-only and specializes
the exact same value. It deliberately does not infer a new recipe
from an arbitrary impredicative instantiation. -/
def Script.genClosed (p : Script 1) (g j : Nat) :
    Check g [O] (.lam (p.code unaryFrame)) (.all j O) :=
  .gen trivial (.lam (p.typed unaryFrame))

def Script.specClosed (p : Script 1) (g j : Nat) (a : Ty) (low : j ≤ g) :
    Check g [O] (.lam (p.code unaryFrame)) O := by
  have eq : inst j 0 a O = O := by cases j <;> rfl
  exact Eq.mp (congrArg (fun t => Check g [O] (.lam (p.code unaryFrame)) t) eq)
    (Check.spec (m:=.lam (p.code unaryFrame)) a low trivial (p.genClosed g j))

def Script.quoteSpecialized (p : Script 1) (g j : Nat) (a : Ty) (low : j ≤ g)
    (ρ : Env) (oldOracle : ρ 0 = .oracle) :
    (Check g [O] (.lam (p.code unaryFrame)) O) ×
      Invω (Own (.num 0)) (Own (.num 0)) (.clos (p.code unaryFrame) ρ) :=
  ⟨p.specClosed g j a low,p.asReceiver ρ oldOracle⟩

/-- Dependent valuation templates choose only actual scoped data for
the very same finite program. The child contract is synthesized at
the selected typed successor frame, not a supplied arbitrary Inv. -/
def dependentTemplate {J : Type} {n : Nat} {Γ : List Ty} (p : Script n)
    (f : J → Frame n Γ) (ρ : J → Env) (x : J → Data) (v : J → Fin n → Nat)
    (held : ∀ j, Ready (f j) (ρ j) (x j) (v j)) :
    (j : J) → Online (.run (p.code (f j)) (ρ j)) (Own (x j)) :=
  fun j => p.quote (f j) (ρ j) (x j) (v j) (held j)

/-- Connect a generated new script to the actual known fixed Comp and
Ind producer, including its exact addressed reply, captured package
and proof-selected branch. No external Inv certificate is accepted.
The old exact source proof is used once; choice below reifies its Eval
certificate, rather than giving a new syntactic algorithm for that
older Comp/Ind module. -/
abbrev InjectedNumber (x : Data) := {b : Bool // x = .num b.toNat}

def recognizeBit : Data → Bool
  | .num 0 => false
  | _ => true

theorem bitRecovers (b : Bool) : recognizeBit (.num b.toNat) = b := by cases b <;> rfl

noncomputable def oldCompProducer :
    Online (.run FixedCompReturnedChoice.Repeated.program initial) InjectedNumber where
  plan :=
    let before := Classical.choice (exactPlanFromEval FixedCompReturnedChoice.Repeated.actual)
    before.plan.bind (fun x =>
      let b := recognizeBit x
      .done ⟨.num b.toNat,⟨b,rfl⟩⟩)
  sound g := by
    let before := Classical.choice (exactPlanFromEval FixedCompReturnedChoice.Repeated.actual)
    have e : before.plan.result g = .num (parity (g 0)).toNat := by
      rw [Plan.dialogue_result,before.exactDialogue]
      rfl
    let f : Data → Plan ((x : Data) × InjectedNumber x) := fun x =>
      let b := recognizeBit x
      .done ⟨.num b.toNat,⟨b,rfl⟩⟩
    change Actual g _ (((before.plan.bind f).result g).1) ((before.plan.bind f).trace g)
    simp only [Plan.result_bind,Plan.trace_bind,Plan.result,Plan.trace,List.append_nil,f,e,bitRecovers]
    exact e ▸ before.actual g

def compScriptProgram (p : Script 1) : E :=
  .bind FixedCompReturnedChoice.Repeated.program (p.code unaryFrame)

def compScriptTyped (p : Script 1) : Check 0 [O] (compScriptProgram p) N :=
  .bind FixedCompReturnedChoice.Repeated.typed.typing (p.typed unaryFrame)

noncomputable def compScriptQuote (p : Script 1) :
    Online (.run (compScriptProgram p) initial) (fun x => InjectedNumber x) := by
  exact oldCompProducer.bindE (fun x bit =>
    let ready : Ready unaryFrame (extend x initial) x (fun _ => bit.1.toNat) :=
      ⟨rfl,rfl,fun _ => bit.2⟩
    (p.quote unaryFrame (extend x initial) x (fun _ => bit.1.toNat) ready).pass
      (fun _ out => ⟨bit.1,out.down.trans bit.2⟩))

/-- The later oracle address is determined by the genuinely returned
signed branch's projected bit, not the old loop numeral. Both further
queries (1 and 2) differ from the original address zero. -/
def afterBranch : Script 1 := .succ 0 (.read 0 (.iter 0 .ret))

theorem oldActualBit (g : Stream) :
    (oldCompProducer.plan.result g).2.1 = parity (g 0) := by
  let before := Classical.choice (exactPlanFromEval FixedCompReturnedChoice.Repeated.actual)
  have same : before.plan.result g = .num (parity (g 0)).toNat := by
    rw [Plan.dialogue_result,before.exactDialogue]
    rfl
  change (((before.plan.bind (fun x =>
    let b := recognizeBit x
    .done (⟨.num b.toNat,⟨b,rfl⟩⟩ : (x : Data) × InjectedNumber x))).result g).2.1) = _
  rw [Plan.result_bind,same]
  exact bitRecovers _

theorem branchScriptFirst (g : Stream) (b : Bool) (ρ : Env) (old : Data)
    (h : Ready unaryFrame ρ old (fun _ => b.toNat)) :
    ((afterBranch.quote unaryFrame ρ old (fun _ => b.toNat) h).plan.trace g).take 5 =
      [.tick,.tick,.tick,.tick,.read (b.toNat+1) (g (b.toNat+1))] := by
  simp only [afterBranch,Script.quote,Online.value,Clocked.value,Clocked.forgetDepth,Online.bindE,
    Online.combine,Burst.readCall,Online.read,Clocked.read,Plan.result,Plan.trace,Plan.trace_bind]
  rfl

theorem joinedCompSelectsAddress (g : Stream) :
    (((compScriptQuote afterBranch).plan.trace g).drop (1+(oldCompProducer.plan.trace g).length)).take 5 =
      [.tick,.tick,.tick,.tick,.read ((parity (g 0)).toNat+1) (g ((parity (g 0)).toNat+1))] := by
  let old := oldCompProducer.plan.result g
  let frameReady : Ready unaryFrame (extend old.1 initial) old.1 (fun _ => old.2.1.toNat) :=
    ⟨rfl,rfl,fun _ => old.2.2⟩
  let suffix := afterBranch.quote unaryFrame (extend old.1 initial) old.1
    (fun _ => old.2.1.toNat) frameReady
  have exactTape : (compScriptQuote afterBranch).plan.trace g =
      .tick :: (oldCompProducer.plan.trace g ++ suffix.plan.trace g) := by
    simp only [compScriptQuote,Online.bindE,Online.combine,Online.pass,Plan.trace,Plan.trace_bind,
      List.append_nil]
    rfl
  rw [exactTape]
  have drop : (.tick :: (oldCompProducer.plan.trace g ++ suffix.plan.trace g)).drop
      (1+(oldCompProducer.plan.trace g).length) = suffix.plan.trace g := by
    rw [Nat.add_comm 1]
    simp only [List.drop_succ_cons]
    have exactDrop (a b : List Mark) : (a++b).drop a.length = b := by
      induction a with
      | nil => rfl
      | cons _ _ ih => exact ih
    exact exactDrop _ _
  rw [drop]
  have head := branchScriptFirst g old.2.1 (extend old.1 initial) old.1 frameReady
  rw [head,show old.2.1 = parity (g 0) from oldActualBit g]

#print axioms joinedCompSelectsAddress
#print axioms oldActualBit
#print axioms branchScriptFirst
#print axioms Script.specClosed
#print axioms dependentTemplate
#print axioms compScriptTyped
#print axioms compScriptQuote
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Effective
