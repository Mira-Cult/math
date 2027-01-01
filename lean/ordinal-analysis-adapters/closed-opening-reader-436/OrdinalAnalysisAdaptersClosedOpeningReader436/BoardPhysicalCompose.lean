import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardGuardLeaves
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree

theorem physicalAppendAccPull (m d : Nat) (p : Position) (k : List Frame)
    (hl : localState p) (h : Acc (Edge (board m d)) (appendPhysical p k)) :
    Acc (Edge (board m d)) p := by
  generalize eq : appendPhysical p k=s at h
  induction h generalizing p with
  | intro s hh ih =>
    constructor
    intro t ht
    cases ht with
    | move x u o a =>
      have he := localAppend (board m d) x u k o a (hl _ List.mem_cons_self)
      have ht : Edge (board m d) (step (board m d) x (u++k) a o) s := eq ▸ .move x (u++k) o a
      exact ih _ ht _ (localPreserved _ _ _ _ _ hl) he.symm

theorem physicalReturnAcc {m d : Nat} {p : Position} (h : Acc (Edge (board m d)) p)
    (hl : localState p) (k : List Frame)
    (ha : Acc (Edge (board m d)) (appendPhysical p k))
    (x : Cell) :
    HasReturn (physicalTree m d p h) x → Acc (Edge (board m d)) (.run x k) := by
  induction h with
  | intro p hh ih =>
    cases p with
    | blocked =>
      rw [physicalTreeBlocked]
      intro hr
      cases hr
    | run y u =>
      cases u with
      | nil =>
        rw [physicalTreeReturn]
        intro hr
        cases hr
        exact ha
      | cons o u =>
        rw [physicalTreeNext]
        intro hr
        cases hr with
        | next f a hd =>
          by_cases hp : legalDigit a o=true
          · simp only [hp,ite_true] at hd
            have he := localAppend (board m d) y u k o a (hl _ List.mem_cons_self)
            have ha' : Acc (Edge (board m d)) (step (board m d) y (u++k) a o) := ha.inv (.move y (u++k) o a)
            exact ih _ (.move y u o a) (localPreserved _ _ _ _ _ hl) (he ▸ ha') hd
          · simp only [hp] at hd
            cases hd

/-- In a local simulation, only returns actually realized on a
physical branch need the continuation proof. Both local source and
target accessibility follow from their actual appended machines. -/
theorem Sim.graftOnReturns {A B C D : Type} {R : A→B→Prop} {S : C→D→Prop}
    {p : ReturnTree A} {q : ReturnTree B}
    (h : Sim R p q) (f : A→ReturnTree C) (g : B→ReturnTree D)
    (k : ∀ a b,R a b→HasReturn p a→HasReturn q b→Sim S (f a) (g b)) :
    Sim S (p.graft f) (q.graft g) := by
  induction p generalizing q with
  | leaf oa =>
    cases oa with
    | none => trivial
    | some a =>
      obtain ⟨b,hab,hb⟩:=h
      exact (k a b hab (.refl _) hb).liftTarget (hb.graft g)
  | node xs ih =>
    intro i
    obtain ⟨t,ht,hm⟩:=h i
    exact ⟨t.graft g,ht.graft g,ih i hm (fun a b hr ha hb=>k a b hr (.next xs i ha) (hb.trans ht.desc))⟩

/-- Actual local physical and reader sequential composition. The
relative proof of the second step may use accessibility of precisely
the returned states, not an all-raw normalization premise. -/
theorem localCompose {m d : Nat} {op : ParameterFreeReaders.Op} {R S : Cell→Value→Prop}
    {p : Position} {c : Config} (hp : localState p)
    (h : LocalSim m d op R p c) (k : List Frame) (l : Stack)
    (h' : ∀ x v,R x v→LocalSim m d op S (.run x k) (.ret v l)) :
    LocalSim m d op S (appendPhysical p k) (appendConfig c l) := by
  intro ha hb
  have aa := physicalAppendAccPull m d p k hp ha
  have ab := appendAccPull op c l hb
  rw [physicalGraft aa hp k ha,readerGraft ab l hb]
  apply Sim.graftOnReturns (h aa ab)
  intro x v hr hs ht
  have ax := physicalReturnAcc aa hp k ha x hs
  have av := returnContinuationAcc ab l hb v ht
  unfold physicalContinuation readerContinuation
  rw [dite_eq_left ax,dite_eq_left av]
  exact h' x v hr ax av

#print axioms localCompose
end Aperture.Graded.Port.DirectReader
