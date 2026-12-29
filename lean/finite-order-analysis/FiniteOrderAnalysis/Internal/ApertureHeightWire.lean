import FiniteOrderAnalysis.Internal.ApertureHeightGuard

/-! The wiring proof uses only the external wire depth; the Build
and Loop proofs instead apply induction to formulas in the diagram. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat}
variable {M : Henkin (vmax+3)} {o : Ops vmax} {a : Data vmax}
  {G T D H A : Store vmax} {d h s t z : Nat} {i j u f l x : N} {r : Bool} {c : Hue vmax} {m : Link}

theorem wire (b : Local M o a d) (h : Nat)
    (p : Scope M o d T z G D) (r : Bool) (v : Safe M o (side r G D) d f) :
    Good o (.wire h z r) f (Safe M o (side r D G) d) := by
  induction h using Nat.strongRecOn generalizing z G D r f with
  | ind h sub =>
    intro k post
    refine b.wires.wire _ _ _ _ _ ?_ (fun _ => hit b.faces p v k post) ?_
    · cases r
      · exact post _ (guard b.faces p.blank.flip (Nat.le_refl _) (Nat.le_refl _) v)
      · exact post _ (guard b.faces p.blank (Nat.le_refl _) (Nat.le_refl _) v)
    · intro n e
      subst h
      have ih := @sub n (Nat.lt_succ_self n)
      constructor <;> apply post <;> apply install b.faces
      · refine ⟨fun _ _ _ l => (b.wires.arr _ _ _ _ _ _ _ l).elim,?_,
          fun _ _ _ _ _ => b.wires.arrOpen _ _ _ _ _⟩
        intro x u k next
        apply b.wires.arrCall
        have q : Safe M o (side (!r) G D) d x := by cases r <;> exact u
        apply ih p (!r) q
        intro y w
        have t : Safe M o (side r G D) d y := by cases r <;> exact w
        exact (inspect b.faces v).2.1 y t _ (fun _ h => ih p r h k next)
      · refine ⟨fun _ _ _ l => (b.wires.paired _ _ _ _ _ _ _ l).elim,
          fun _ _ _ _ => b.wires.pairedCall _ _ _ _ _ _,?_⟩
        intro A H u k next
        apply b.wires.pairedOpen
        obtain ⟨K,q⟩ := extend M (by omega) (side r G D) A
        apply (inspect b.faces v).2.2 A K q
        intro y w
        cases r
        · exact ih (p.ext q u) false w k next
        · exact ih (p.ext u q) true w k next

theorem poolCons (b : Local M o a d) (p : Pool M o G d l) (v : Safe M o G d x) :
    Pool M o G d (a.cons x l) := by
  intro y h
  rcases b.builders.cons _ _ _ h with q|q
  · exact v.change b.visible q
  · exact p y q

theorem poolMove (b : Local M o a d) (p : Pool M o G d l) (u : Cons M G A H) :
    Pool M o H d (a.moved l) := by
  intro y h
  obtain ⟨x,e,t⟩ := b.builders.moved _ _ h
  exact (guard b.faces (stepShift u) (Nat.le_refl _) (Nat.le_refl _) (p x e)).change b.visible t

theorem builds (b : Local M o a d) : ∀ n, Builds M o d n := by
  apply buildInduction b.visible
  · intro G l x p k post
    exact b.builders.zero _ _ _ fun y h => post y (p y h)
  intro n ih G l x p k post
  refine b.builders.succ _ _ _ _ (fun y t => post y (p y t)) ?_ ?_ ?_ ?_
  · apply post
    apply install b.faces
    refine ⟨fun _ _ _ t => (b.builders.clos _ _ _ _ _ t).elim,?_,?_⟩
    · intro y v j next
      exact b.builders.closCall _ _ _ _ (ih G _ y (poolCons b p v) j next)
    · intro A H u j next
      exact b.builders.closOpen _ _ _ (ih H _ _ (poolMove b p u) j next)
  · apply ih G l x p
    intro y v
    apply b.builders.second
    exact ih G l y p _ fun _ t => (inspect b.faces v).2.1 _ t k post
  · apply ih G l x p
    intro y v
    apply b.builders.unsealStep
    obtain ⟨A,u⟩ := pivot b.visible d G
    obtain ⟨H,e⟩ := extend M (by omega) G A
    exact (inspect b.faces v).2.2 A H e _ fun _ w =>
      wire b d (.base u e) false w k post
  · apply ih G l x p
    intro y v
    apply b.builders.unsealStep
    obtain ⟨A,u⟩ := reading M G .zero
    obtain ⟨H,e⟩ := extend M (by omega) G A
    exact (inspect b.faces v).2.2 A H e _ fun _ w =>
      b.faces.transport _ _ _ _ _ (post _
        (guard b.faces (replay u e).flip (Nat.le_refl _) (Nat.le_refl _) w))

theorem loops (b : Local M o a d) : ∀ n, Loops M o d n := by
  apply loopInduction b.visible
  · intro G f x _ v k post
    exact b.iterators.zero _ _ _ (post _ v)
  intro n ih G f x u v k post
  exact b.iterators.succ _ _ _ _
    ((inspect b.faces u).2.1 _ v _ (fun _ w => ih G f _ u w k post))

end Aperture.Names.Mixed.Height
