import PRAL2Bridge.PRAProgramsModelTransfer

/-! Finite arithmetic case splits as literal L2 derivations from the
existing arbitrary-model PRA completeness and proof translation. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open Aperture.PRA.Object (Tm Fm)
open LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def rejectPredicates {k : Nat} : List (PR k) → Fm
  | []=>.bot
  | f::fs=>.imp (.imp (predicateFormula f) .bot) (rejectPredicates fs)

namespace Source
open Aperture.PRA Aperture.PRA.Object

theorem rejectPredicatesSound {k : Nat} {M : Type} [Ops M] [Model M] (fs : List (PR k)) (ν : Nat→M)
    (h : ∃ f∈fs,eval f (fun i=>ν i.val)=O) : (rejectPredicates fs).holds ν := by
  induction fs with
  | nil=>simp at h
  | cons r rs ih=>
    intro neg
    obtain ⟨f,hf,hq⟩:=h
    rcases List.mem_cons.mp hf with e|rest
    · subst f
      apply False.elim
      apply neg
      simpa [predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero,O] using hq
    · exact ih ⟨f,rest,hq⟩

theorem predicateCaseProof {k : Nat} (g : PR k) (fs : List (PR k))
    (law : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin k→M,
      eval g xs=O→∃ f∈fs,eval f xs=O) :
    Aperture.PRA.Object.Derives plain [] (.imp (predicateFormula g) (rejectPredicates fs)) := by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _ d
  apply rejectPredicatesSound
  apply law M
  simpa [predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero,O] using d
end Source

private theorem eliminateRejected {k : Nat} (fs : List (PR k)) (ts : Fin k→Term)
    (h : D T Γ (translate (envTerms ts) (rejectPredicates fs)))
    (neg : ∀ f∈fs,D T Γ (.imp (translate (envTerms ts) (predicateFormula f)) .bot)) : D T Γ .bot := by
  induction fs with
  | nil=>exact h
  | cons f fs ih=>
    exact ih (mp h (neg f (by simp))) (fun r hr=>neg r (by simp [hr]))

theorem graphFiniteCaseSplit {k : Nat} (g : PR k) (fs : List (PR k))
    (law : ∀ (M : Type) [Aperture.PRA.Ops M] [Aperture.PRA.Model M],∀ xs : Fin k→M,
      Aperture.PRA.eval g xs=Aperture.PRA.O→∃ f∈fs,Aperture.PRA.eval f xs=Aperture.PRA.O)
    (ts : Fin k→Term) (d : D T Γ (graph g ts (.num 1))) (goal : L2.Form)
    (branch : ∀ f∈fs,D T (Γ++[graph f ts (.num 1)]) goal) : D T Γ goal := by
  have p : D T [] (.imp (translate (envTerms ts) (predicateFormula g))
      (translate (envTerms ts) (rejectPredicates fs))) :=
    praLiteralTransfer (Source.predicateCaseProof g fs law) (envTerms ts)
  have cases := mp (weaken p (by simp)) ((predicateRead g ts).mpr d)
  let Δ:=Γ++[.neg goal]
  have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
  apply mp ((under T Γ).clavius goal)
  apply introImp
  apply botElimGraph
  apply eliminateRejected fs ts (weaken cases ext)
  intro f hf
  let p:=translate (envTerms ts) (predicateFormula f)
  apply introImp
  let K := under T (Δ++[p])
  have pg : D T (Δ++[p]) (graph f ts (.num 1)):=(predicateRead f ts).mp (hyp (by simp [p]))
  have d' : D T (Δ++[p]) (.imp (graph f ts (.num 1)) goal):=
    weaken (introImp (branch f hf)) (fun q h=>List.mem_append_left _ (ext q h))
  exact K.mp (K.mp (K.ex_falso goal .bot) (hyp (p:=.neg goal) (by simp [Δ]))) (K.mp d' pg)

#print axioms graphFiniteCaseSplit
end L2Logic.ACA0.Context
