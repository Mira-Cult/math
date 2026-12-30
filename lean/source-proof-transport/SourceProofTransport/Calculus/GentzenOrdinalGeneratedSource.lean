import SourceProofTransport.Calculus.GentzenOrdinalSetMethods
import SourceProofTransport.Common.FixedCompChoiceRepeated

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote
open Aperture.Pure.Oracle (E Data Job Run Eval Dialogue Has follow join reached)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)

def Plan.dialogue : Plan Data → Dialogue
  | .done x => .leaf x
  | .tick r => r.dialogue
  | .ask i k => .read i (fun n => (k n).dialogue)

theorem Plan.dialogue_bind (p : Plan Data) (f : Data → Plan Data) :
    (p.bind f).dialogue = join p.dialogue (fun x => (f x).dialogue) := by
  induction p with
  | done => rfl
  | tick _ ih => exact ih
  | ask i _ ih => simp only [Plan.bind,Plan.dialogue,join,ih]

theorem Plan.dialogue_result (p : Plan Data) (g : Stream) : p.result g = follow g p.dialogue := by
  induction p with
  | done => rfl
  | tick _ ih => exact ih
  | ask i _ ih => exact ih (g i)

private theorem joinCongrOn (t : Dialogue) (k l : Data → Dialogue)
    (e : ∀ x, Has x t → k x = l x) : join t k = join t l := by
  induction t with
  | leaf x => exact e _ .here
  | read i f ih =>
    simp only [join]
    congr
    funext n
    exact ih n (fun x h => e x (.next h))

structure Exact (j : Job) (t : Dialogue) where
  plan : Plan Data
  exactDialogue : plan.dialogue = t
  actual : ∀ g, Actual g j (plan.result g) (plan.trace g)

def Exact.one {j x} (run : ∀ g, Actual g j x [.tick]) : Exact j (.leaf x) :=
  ⟨.tick (.done x),rfl,run⟩

def Exact.newParent {j l t} (p : Exact j t)
    (form : ∀ {g x m}, Actual g j x m → Actual g l x (.tick::m)) :
    Exact l t := ⟨.tick p.plan,p.exactDialogue,fun g => form (p.actual g)⟩

/-- Reifies a given exact source semantic proof. No replay, pretty
printed value recognition, or role-use tariff is imported as evidence.
This existence bridge uses choice in selecting positive proof branches;
plans supplied directly by syntax remain an independent constructive path. -/
noncomputable def Exact.combine {j l t} {after : Data → Job} {k : Data → Dialogue}
    (p : Exact j t) (next : ∀ x, Has x t → Nonempty (Exact (after x) (k x)))
    (form : ∀ {g x y a b}, Actual g j x a → Actual g (after x) y b →
      Actual g l y (.tick::(a++b))) :
    Exact l (join t k) := by
  classical
  let choose := fun x hx => Classical.choice (next x hx)
  let pick := fun x => if h : Has x t then (choose x h).plan else .done x
  refine ⟨.tick (p.plan.bind pick),?_,?_⟩
  · change (p.plan.bind pick).dialogue = join t k
    rw [Plan.dialogue_bind,p.exactDialogue]
    exact joinCongrOn t _ _ (fun x h => by simpa only [pick,dite_eq_left h] using (choose x h).exactDialogue)
  · intro g
    simp only [Plan.result,Plan.trace,Plan.result_bind,Plan.trace_bind]
    have mx : Has (p.plan.result g) t := by
      rw [Plan.dialogue_result,p.exactDialogue]
      exact reached g t
    simp only [pick,dite_eq_left mx]
    exact form (p.actual g) ((choose _ mx).actual g)

theorem exactPlanFromEval {j t} (eval : Eval j t) : Nonempty (Exact j t) := by
  induction eval with
  | ret => exact ⟨Exact.one (fun _ => .ret)⟩
  | lam => exact ⟨Exact.one (fun _ => .lam)⟩
  | zero => exact ⟨Exact.one (fun _ => .zero)⟩
  | succ hs => exact ⟨Exact.one (fun _ => .succ hs)⟩
  | call _ ih => obtain ⟨p⟩ := ih; exact ⟨p.newParent Actual.call⟩
  | beta _ ih => obtain ⟨p⟩ := ih; exact ⟨p.newParent Actual.beta⟩
  | recN hs _ ih => obtain ⟨p⟩ := ih; exact ⟨p.newParent (Actual.recN hs)⟩
  | read => exact ⟨⟨.ask _ (fun n => .done (.num n)),rfl,fun _ => .read⟩⟩
  | base => exact ⟨Exact.one (fun _ => .base)⟩
  | bind _ _ ih jh => obtain ⟨p⟩ := ih; exact ⟨p.combine jh Actual.bind⟩
  | step _ _ ih jh => obtain ⟨p⟩ := ih; exact ⟨p.combine jh Actual.step⟩
  | advance _ _ ih jh => obtain ⟨p⟩ := ih; exact ⟨p.combine jh Actual.advance⟩

inductive AtMost : Nat → Dialogue → Prop where
  | leaf {h x} : AtMost h (.leaf x)
  | read {h i k} : (∀ n, AtMost h (k n)) → AtMost (h+1) (.read i k)

theorem Plan.hasDepth (p : Plan Data) {h} (bound : AtMost h p.dialogue) : Depth h p := by
  induction p generalizing h with
  | done => exact .done
  | tick _ ih => exact .tick (ih bound)
  | ask i k ih => cases bound with | read hs => exact .ask (fun n => ih n (hs n))

theorem Exact.funded {j t} (p : Exact j t) {h} (bound : AtMost h t) : Depth h p.plan :=
  p.plan.hasDepth (p.exactDialogue.symm ▸ bound)

theorem Actual.iterFloor {g j y tape} (r : Actual g j y tape) :
    ∀ z h n, j = .iter z h n → n+1 ≤ tape.length := by
  induction r <;> intro z h n eq <;> cases eq
  · simp
  · rename_i before after
    simp only [List.length_cons,List.length_append]
    have low := before _ _ _ rfl
    omega

namespace Generated
open Aperture.Tier.FixedCompReturnedChoice
open Repeated

theorem original_program_has_plan :
    ∃ p : Exact (.run Repeated.program Aperture.Pure.Oracle.initial) Repeated.expected,
      Depth 1 p.plan ∧ ∀ g, p.plan.result g = .num (parity (g 0)).toNat := by
  obtain ⟨p⟩ := exactPlanFromEval Repeated.actual
  refine ⟨p,p.funded (.read (fun _ => .leaf)),fun g => ?_⟩
  rw [Plan.dialogue_result,p.exactDialogue]
  rfl

theorem returned_actual_suffix_has_finite_plan (n : Nat) :
    ∃ p : Exact (.run afterLoop (eReply n)) (.leaf (.num (parity n).toNat)), Depth 0 p.plan := by
  obtain ⟨p⟩ := exactPlanFromEval (after_actual n)
  exact ⟨p,p.funded .leaf⟩

/-- The real returned continuation iterates the same actual captured
Comp code; a cost upper bound independent of its actual reply fails
even with a fixed source and a fixed conclusion type. -/
theorem returned_suffix_cost_floor {g n y tape}
    (h : Actual g (.run afterLoop (eReply n)) y tape) : n+1 ≤ tape.length := by
  change Actual g (.run (.bind (.call 2 0) observeChoice) (eReply n)) y tape at h
  cases h with
  | bind first _ =>
    cases first with
    | call applied =>
      change Actual g (.invoke ready (.num n)) _ _ at applied
      cases applied with
      | beta run =>
        cases run with
        | recN visible all =>
          have same : n = _ := Data.num.inj visible
          cases same
          have low := all.iterFloor _ _ _ rfl
          simp only [List.length_cons,List.length_append]
          omega

#print axioms Exact.combine
#print axioms original_program_has_plan
#print axioms returned_suffix_cost_floor
end Generated
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote
