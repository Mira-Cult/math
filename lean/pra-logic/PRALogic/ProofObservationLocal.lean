import PRALogic.ProofObservation

set_option autoImplicit false
namespace Aperture.PRA.Object.Automation.ProtocolLocals
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Object.Automation
open Aperture.Bridge (PR)

/-- Monitor law only at the computed certificate. The actual object invariant
 supplies this exact certificate, so no stronger arbitrary-certificate property
 is needed. -/
def LiveAtCert (p : Protocol) (as : List (PR 2)) : Prop :=
  ∀ (M : Type) [Ops M] [Model M], ∀ a ∈ as, ∀ i x : M,
    at1 p.check x = O → at3 p.valid i x (at2 p.cert i x) = O → at2 a i x = O

private theorem baseLocal (p : Protocol)
    (locals : ∀ (M : Type) [Ops M] [Model M], ∀ x : M, p.Local x) :
    Derives plain [protocolInput p] ((protocolMatrix p).plug .zero) := by
  pra_model M sat ν ctx
  have h := ctx (protocolInput p) (by simp)
  simp only [protocolInput,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at h
  rw [Fm.holdsPlug]
  simp only [protocolMatrix,Fm.holds,Tm.valThree,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,extend]
  rw [Protocol.certZ]
  exact (locals M _).start h

private theorem stepLocal (p : Protocol)
    (locals : ∀ (M : Type) [Ops M] [Model M], ∀ x : M, p.Local x) :
    let k := Recipe.fresh [protocolInput p] (protocolMatrix p)
    Derives plain ((protocolMatrix p).plug (.var k)::[protocolInput p])
      ((protocolMatrix p).plug (.succ (.var k))) := by
  dsimp only
  pra_model M sat ν ctx
  let k := Recipe.fresh [protocolInput p] (protocolMatrix p)
  have h := ctx (protocolInput p) (by simp)
  simp only [protocolInput,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at h
  have ih := ctx ((protocolMatrix p).plug (.var k)) (by simp [k])
  rw [Fm.holdsPlug] at ih ⊢
  simp only [protocolMatrix,Fm.holds,Tm.valThree,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,extend] at ih ⊢
  rw [Protocol.certS]
  exact (locals M _).step _ _ h ih

private theorem localMonitor (p : Protocol) (as : List (PR 2))
    (live : LiveAtCert p as) (a : PR 2) (ha : a ∈ as) :
    Derives plain ((protocolMatrix p).plug (.var 1)::[protocolInput p]) (monitor a) := by
  pra_model M sat ν ctx
  have h := ctx (protocolInput p) (by simp)
  have ih := ctx ((protocolMatrix p).plug (.var 1)) (by simp)
  simp only [protocolInput,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at h
  rw [Fm.holdsPlug] at ih
  simp only [protocolMatrix,Fm.holds,Tm.valThree,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,extend] at ih
  unfold monitor
  pra_read
  exact live M a ha _ _ h ih

private theorem allLocalMonitors (p : Protocol) (as : List (PR 2))
    (live : LiveAtCert p as) :
    Solved plain (as.map fun a => ⟨(protocolMatrix p).plug (.var 1)::[protocolInput p], monitor a⟩) := by
  induction as with
  | nil => exact .nil
  | cons a rest ih =>
    exact .cons (localMonitor p (a::rest) live a (by simp))
      (ih (fun M _ _ b hb => live M b (List.mem_cons_of_mem _ hb)))

/-- The exact free-variable object encoding of a finite roster of
Protocol.observed conclusions. Local recurrence and monitor premises
are the only semantic input; the one shared invariant is actually
proved using the object induction recipe. -/
theorem fromLocalAtCert (p : Protocol) (as : List (PR 2))
    (locals : ∀ (M : Type) [Ops M] [Model M], ∀ x : M, p.Local x)
    (live : LiveAtCert p as) :
    Derives plain [] (protocolObservedClaim p as) := by
  apply (protocolObservedRecipe p as).finish
  rw [observedGoals]
  exact .cons (baseLocal p locals)
    (.cons (stepLocal p locals) (allLocalMonitors p as live))

end Aperture.PRA.Object.Automation.ProtocolLocals
