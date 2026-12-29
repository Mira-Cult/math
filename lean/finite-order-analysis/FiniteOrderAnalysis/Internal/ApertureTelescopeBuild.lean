import FiniteOrderAnalysis.Internal.ApertureTelescopeWire

namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat} {M : Henkin (vmax+4)} {o : Ops vmax} {a : Data vmax} [sol : Solution M o]
  {G T D H A : Store vmax} {d h s t z i j u f l x m : N} {r : Bool} {c : Hue vmax}

theorem poolCons (b : Local M o a d) (p : Pool M o G d l) (v : Safe M o G d x) :
    Pool M o G d (a.cons x l) := by
  intro y h
  rcases b.builders.cons _ _ _ h with q|q
  · exact v.change q
  · exact p y q

theorem poolMove (b : Local M o a d) (p : Pool M o G d l) (u : Cons M G A H) :
    Pool M o H d (a.moved l) := by
  intro y h
  obtain ⟨x,e,t⟩ := b.builders.moved _ _ h
  exact (guard b (stepShift u) (p x e)).change t

theorem builds (b : Local M o a d) : ∀ n, Builds M o d n := by
  apply buildInduction b.visible
  · intro G l x p k post
    exact b.builders.zero _ _ _ fun y h => post y (p y h)
  intro n ih G l x p k post
  refine b.builders.succ _ _ _ _ (fun y t => post y (p y t)) ?_ ?_ ?_ ?_
  · apply post
    apply install b
    refine ⟨fun _ _ _ t => (b.builders.clos _ _ _ _ _ t).elim,?_,?_⟩
    · intro y v j next
      exact b.builders.closCall _ _ _ _ (ih G _ y (poolCons b p v) j next)
    · intro A H u j next
      exact b.builders.closOpen _ _ _ (ih H _ _ (poolMove b p u) j next)
  · apply ih G l x p
    intro y v
    apply b.builders.second
    exact ih G l y p _ fun _ t => (inspect b v).2.1 _ t k post
  · apply ih G l x p
    intro y v
    apply b.builders.unsealStep
    obtain ⟨A,u⟩ := pivot (M:=M) (o:=o) d G
    obtain ⟨H,e⟩ := extend M (by omega) G A
    exact (inspect b v).2.2 A H e _ fun _ w =>
      wires b d false G H G .zero _ (.base u e) w k post
  · apply ih G l x p
    intro y v
    apply b.builders.unsealStep
    obtain ⟨A,u⟩ := reading M G .zero
    obtain ⟨H,e⟩ := extend M (by omega) G A
    exact (inspect b v).2.2 A H e _ fun _ w =>
      b.faces.transport _ _ _ _ _ (post _
        (guard b (replay u e).flip w))

theorem loops (b : Local M o a d) : ∀ n, Loops M o d n := by
  apply loopInduction b.visible
  · intro G f x _ v k post
    exact b.iterators.zero _ _ _ (post _ v)
  intro n ih G f x u v k post
  exact b.iterators.succ _ _ _ _
    ((inspect b u).2.1 _ v _ (fun _ w => ih G f _ u w k post))

end Aperture.Names.Mixed.Telescopic
