import PRALogic.ProofAutomation

/-!
# Shared-invariant protocol observations

One induction is shared by every monitor. A finite monitor roster produces
exactly one local object sequent per monitor, plus the two induction sequents.
-/
set_option autoImplicit false
namespace Aperture.PRA.Object.Automation
open Bridge

/-- Nonempty conjunction, with a singleton left as the original atom. -/
def allForms : List Fm → Fm
  | [] => .imp .bot .bot
  | [p] => p
  | p::q::ps => p.conj (allForms (q::ps))

theorem allFormsIntro (A : Theory) (Γ : List Fm) (fs : List Fm)
    (h : ∀ f ∈ fs, Derives A Γ f) : Derives A Γ (allForms fs) := by
  induction fs with
  | nil => exact .impI (.hyp (by simp))
  | cons p rest ih =>
    cases rest with
    | nil => exact h p (by simp)
    | cons q qs =>
      exact (hilbert A Γ).and_intro (h p (by simp))
        (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)))

/-- Shared proof of the invariant is not copied into the residual list.
Every monitor may use it as a contextual object hypothesis. -/
def sharedObservation (Γ : List Fm) (inv : Fm)
    (proveInv : Recipe ⟨Γ,inv⟩) (fs : List Fm) : Recipe ⟨Γ,allForms fs⟩ where
  obligations := proveInv.obligations ++ fs.map (fun f => ⟨inv::Γ,f⟩)
  assemble A h := by
    have invProof := proveInv.assemble A
      (fun r hr => h r (List.mem_append.mpr (.inl hr)))
    apply allFormsIntro
    intro f hf
    exact Derives.impE (Derives.impI (h ⟨inv::Γ,f⟩
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨f,hf,rfl⟩))))) invProof

def monitor (a : PR 2) : Fm :=
  .eq (.two a (.var 1) (.var 0)) (.succ .zero)

def protocolObservedClaim (p : Protocol) (as : List (PR 2)) : Fm :=
  .imp (protocolInput p) (allForms (as.map monitor))

def protocolObservedRecipe (p : Protocol) (as : List (PR 2)) :
    Recipe ⟨[],protocolObservedClaim p as⟩ :=
  Recipe.introWith (sharedObservation [protocolInput p]
    ((protocolMatrix p).plug (.var 1))
    (Recipe.induction [protocolInput p] (protocolMatrix p) (.var 1))
    (as.map monitor))

/-- Ordered exact obligation roster, with one shared pair of induction
obligations independent of the number of observations. -/
theorem observedGoals (p : Protocol) (as : List (PR 2)) :
    (protocolObservedRecipe p as).obligations =
      [⟨[protocolInput p],(protocolMatrix p).plug .zero⟩,
       ⟨(protocolMatrix p).plug (.var (Recipe.fresh [protocolInput p] (protocolMatrix p))) ::
          [protocolInput p],
        (protocolMatrix p).plug (.succ (.var (Recipe.fresh [protocolInput p] (protocolMatrix p))))⟩] ++
      (as.map fun a => ⟨(protocolMatrix p).plug (.var 1)::[protocolInput p], monitor a⟩) := by
  simp only [protocolObservedRecipe,Recipe.introWith,Recipe.map,sharedObservation,
    Recipe.induction,Recipe.inductionWith,Recipe.combine,Recipe.hole,List.map_map,Function.comp_def,List.cons_append,List.nil_append]

theorem observedCount (p : Protocol) (as : List (PR 2)) :
    (protocolObservedRecipe p as).obligations.length = as.length + 2 := by
  rw [observedGoals]
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_map]
  omega

end Aperture.PRA.Object.Automation
