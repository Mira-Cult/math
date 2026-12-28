import PRALogic.ProofObservation

set_option autoImplicit false
namespace PRALogic.Tests.ProofObservation
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Object.Automation
open Aperture.Bridge (PR)

def Live (p : Protocol) (as : List (PR 2)) : Prop :=
  ∀ (M : Type) [Ops M] [Model M], ∀ a ∈ as, ∀ i x c : M,
    at1 p.check x = O → at3 p.valid i x c = O → at2 a i x = O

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
    (live : Live p as) (a : PR 2) (ha : a ∈ as) :
    Derives plain ((protocolMatrix p).plug (.var 1)::[protocolInput p]) (monitor a) := by
  pra_model M sat ν ctx
  have h := ctx (protocolInput p) (by simp)
  have ih := ctx ((protocolMatrix p).plug (.var 1)) (by simp)
  simp only [protocolInput,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at h
  rw [Fm.holdsPlug] at ih
  simp only [protocolMatrix,Fm.holds,Tm.valThree,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,extend] at ih
  unfold monitor
  pra_read
  exact live M a ha _ _ _ h ih

private theorem allLocalMonitors (p : Protocol) (as : List (PR 2))
    (live : Live p as) :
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
theorem fromLocal (p : Protocol) (as : List (PR 2))
    (locals : ∀ (M : Type) [Ops M] [Model M], ∀ x : M, p.Local x)
    (live : Live p as) :
    Derives plain [] (protocolObservedClaim p as) := by
  apply (protocolObservedRecipe p as).finish
  rw [observedGoals]
  exact .cons (baseLocal p locals)
    (.cons (stepLocal p locals) (allLocalMonitors p as live))

theorem oneLiteral (p : Protocol) (a : PR 2) :
    protocolObservedClaim p [a] =
      .imp (.eq (.one p.check (.var 0)) (.succ .zero))
        (.eq (.two a (.var 1) (.var 0)) (.succ .zero)) := rfl

theorem twoLiteral (p : Protocol) (a b : PR 2) :
    protocolObservedClaim p [a,b] =
      .imp (.eq (.one p.check (.var 0)) (.succ .zero))
        ((.eq (.two a (.var 1) (.var 0)) (.succ .zero) : Fm).conj
          (.eq (.two b (.var 1) (.var 0)) (.succ .zero))) := rfl

theorem twoCount (p : Protocol) (a b : PR 2) :
    (protocolObservedRecipe p [a,b]).obligations.length = 4 :=
  observedCount p [a,b]

theorem threeCount (p : Protocol) (a b c : PR 2) :
    (protocolObservedRecipe p [a,b,c]).obligations.length = 5 :=
  observedCount p [a,b,c]

#print axioms observedGoals
#print axioms observedCount
#print axioms protocolObservedRecipe
#print axioms fromLocal
#print axioms oneLiteral
#print axioms twoLiteral
#print axioms twoCount
#print axioms threeCount
end PRALogic.Tests.ProofObservation
