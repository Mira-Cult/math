import SourceProofTransport.Calculus.GentzenTypedEGeneratedFamily

namespace Aperture.Tier.GentzenTypedECompositional.Ordinal
open Aperture.Gentzen.FiniteSponsor
open Aperture.Pure.Oracle (E Data Dialogue Eval Has)
open Aperture.Descent (Stream)
open Scoped (Fit EnvOK M)

inductive Book : Nat → Type where
  | empty : Book 0
  | push {h} : Book h → List Cfg → Book (h+1)

def empty : (h : Nat) → Book h
  | 0 => .empty
  | h+1 => .push (empty h) []

def merge : {h : Nat} → Book h → Book h → Book h
  | 0,.empty,.empty => .empty
  | _+1,.push l xs,.push r ys => .push (merge l r) (xs++ys)

def grade : {h : Nat} → Book h → Counts h
  | 0,.empty => .zero
  | _+1,.push xs here => .snoc (grade xs) (weight here)

/-- Actual local E proof visits are certified. Additional older source
delegation is a *separate* policy premise, never inferred from a cheap
comparison or a matching printed type. -/
inductive LocalOrOlder (g : Stream)
    (Admitted : ∀ h, Cfg → List Cfg → Book h → Prop) :
    (h : Nat) → Cfg → List Cfg → Book h → Prop where
  | syntax {h c xs} : Unpack g c xs → LocalOrOlder g Admitted h c xs (empty h)
  | older {h c xs children} : Admitted h c xs children → LocalOrOlder g Admitted h c xs children

inductive Step (g : Stream) (Admitted : ∀ h, Cfg → List Cfg → Book h → Prop) :
    {h : Nat} → Book h → Book h → Prop where
  | deeper {h xs ys} {peers : List Cfg} : Step g Admitted (h:=h) xs ys →
      Step g Admitted (.push xs peers) (.push ys peers)
  | replace {h} {below children : Book h} {before after : List Cfg}
      {root : Cfg} {peers : List Cfg} :
      LocalOrOlder g Admitted h root peers children →
      weight peers < root.balance →
      Step g Admitted (.push (merge below children) (before++peers++after))
        (.push below (before++root::after))

theorem exact_ordinal_step {g admitted h} {a b : Book h} (edge : Step g admitted a b) :
    Replacement (grade a) (grade b) := by
  induction edge with
  | deeper _ ih => exact .keep ih
  | replace clause pay =>
    apply Replacement.mark
    simp only [weight_append,weight]
    omega

theorem terminates {g admitted h} :
    WellFounded (fun a b : Book h => Step g admitted a b) :=
  Subrelation.wf (fun {_ _} s => replacementDrops (exact_ordinal_step s))
    (InvImage.wf grade (coefficientWF h))

theorem actual_logical_visit {g admitted h} (under : Book h) {root xs}
    (old : Unpack g root xs) :
    Step g admitted (.push (merge under (empty h)) xs) (.push under [root]) := by
  simpa only [List.nil_append,List.append_nil] using
    (Step.replace (g:=g) (Admitted:=admitted) (below:=under) (before:=[]) (after:=[])
      (LocalOrOlder.syntax old) old.paid)

theorem no_unpaid_same_slot_clone {g admitted h} {root : Cfg} {kids : Book h}
    (_permit : LocalOrOlder g admitted h root [root,root] kids) :
    ¬ weight [root,root] < root.balance := by
  -- This exclusion is independent of any supplied permission token.
  simp only [weight,Nat.add_zero]
  omega

/-- Certificate for the original typed source plate. The upper list
coefficient is the effective constructor quote; older coefficients
initially contain no new proof debt. -/
structure Fundamental (m : E) (ρ : Env) (n h : Nat) (P : Candidate) where
  t : Dialogue
  billed : Bill (.run m ρ) t n
  correct : ∀ x, Has x t → P x
  ranked : Book (h+1)
  exactRank : ranked = .push (empty h) [certified billed]

theorem fundamental {k g Γ e a n} (d : Fit k g Γ e a n) {α ρ}
    (fit : EnvOK k α Γ ρ) (h : Nat) :
    Nonempty (Fundamental e ρ n h (M k α a)) := by
  obtain ⟨t,p,ok⟩ := d.sound fit
  exact ⟨⟨t,p,ok,.push (empty h) [certified p],rfl⟩⟩

theorem quote_is_top {m ρ n h P} (d : Fundamental m ρ n h P) :
    (topPair (grade d.ranked)).1 = n := by
  rw [d.exactRank]
  simp [grade,weight,certified,topPair]

theorem normalizes_source_generated {k g Γ e a n} (d : Fit k g Γ e a n) {α ρ}
    (fit : EnvOK k α Γ ρ) (h : Nat)
    (g₀ : Stream) (older : ∀ j, Cfg → List Cfg → Book j → Prop) :
    Nonempty (Fundamental e ρ n h (M k α a)) ∧
    WellFounded (fun x y : Book (h+1) => Step g₀ older x y) :=
  ⟨fundamental d fit h,terminates⟩

/-- An actual finite recN at the named slot inherits the structural
quote from its previously supplied typed loop. The enclosing recN
administrative constructor is one distinct header, not a new clock. -/
theorem finite_recursion {ρ : Env} {z step index n c : Nat} {P : Candidate}
    (literal : ρ index = .num n)
    (root : Budget (.iter (ρ z) (ρ step) n) c P) (g : Stream) :
    ∃ t, Eval (.run (.recN z step index) ρ) t ∧ (∀ x, Has x t → P x) ∧
      ∃ (b : Bill (.iter (ρ z) (ρ step) n) t c) (visits : Nat),
        1+visits ≤ 1+c ∧ Steps g visits [certified b] [] := by
  obtain ⟨t,b,okay⟩ := root
  obtain ⟨work,cap,cleared⟩ := clears_within_budget g [certified b]
  refine ⟨t,.recN literal b.readback,okay,b,work,?_,cleared⟩
  simpa [weight,certified] using cap


theorem actual_repeated_source {ρ : Env} {z step index n k : Nat} {P : Candidate}
    {f : Data} {cap : Env} (same : ρ step = repeatValue f cap) (chosen : ρ index = .num n)
    (base : P (ρ z)) (endo : BFn k P P f) (g : Stream) :
    ∃ t, Eval (.run (.recN z step index) ρ) t ∧ (∀ x, Has x t → P x) ∧
      ∃ (b : Bill (.iter (ρ z) (ρ step) n) t (1+n*(k+4))) (v : Nat),
        1+v ≤ 2+n*(k+4) ∧ Steps g v [certified b] [] := by
  have q : Budget (.iter (ρ z) (ρ step) n) (1+n*(k+4)) P := by
    rw [same]
    exact repeated_finite base endo n
  obtain ⟨t,exactEntry,values,b,v,paid,steps⟩ := finite_recursion chosen q g
  exact ⟨t,exactEntry,values,b,v,by omega,steps⟩

theorem pr_confirms_source_progress {g admitted h} {a b : Book h} (e : Step g admitted a b) :
    Aperture.Bridge.test (coefficientPR h) (packCounts (grade a)) (packCounts (grade b)) = 1 :=
  replacementPR (exact_ordinal_step e)

/-- The source factory supplies an actual existence witness for the
ordinal seed, rather than assuming a ranked continuation. The
immutable provider, old slots, half-lazy phase quote and latent call
budget all derive from the same finite input plan. -/
theorem generated_provider_fundamental
    (plan : Scoped.GeneratedFamily.Plan) (ρ : Env) {P : Candidate} {x : Data}
    (px : P x) (g : Stream) :
    let provider := plan.build ρ
    let height := provider.height
    Eval (.run plan.source ρ) (.leaf provider.value) ∧
    (∃ (t : Dialogue) (b : Bill (.invoke provider.value x) t plan.quote),
      (∀ y, Has y t → P y) ∧
      (topPair (grade (.push (empty height) [certified b]))).1 = plan.quote ∧
      (∃ visits, visits ≤ plan.quote ∧ Steps g visits [certified b] [])) := by
  intro provider height
  have q := plan.quantitative ρ P x px
  obtain ⟨t,b,okay⟩ := q
  obtain ⟨v,cap,cleared⟩ := clears_within_budget g [certified b]
  refine ⟨plan.formation ρ,t,b,okay,?_,v,?_,cleared⟩
  · simp [topPair,grade,weight,certified]
  · simpa [weight,certified] using cap

#print axioms exact_ordinal_step
#print axioms normalizes_source_generated
#print axioms finite_recursion
#print axioms generated_provider_fundamental

end Aperture.Tier.GentzenTypedECompositional.Ordinal
