import PrimitiveDescent.Internal.PRDescentEmitterPlan

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
variable {c : Ctx} {p q : Pf} {a : Fm} {s : SortTy} {i : Nat}
  {t u : Tm} {r : Seq} {x : PAAxiom}

theorem emitNegR (I : Compiled g c p) :
    Compiled g c (.negR p) := by
  descent_unary_row 11 using (I N (l::L) R.tail (l+1))
  · descent_open_ports
    exact portsSpec hg hn (prepend hl ha) (tailSpec hb) (incr hl)
  descent_close_ports
  have hr := frontPSpec g hl hb
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [tailNs,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec hr (bindSpec hx)

theorem emitImpL (I : Compiled g c p) (J : Compiled g c q) :
    Compiled g c (.impL p q) := by
  descent_binary_row 12 [(I N L.tail (l::R) (l+1)), (J N ((l+1)::L.tail) R (l+2))]
  · descent_open_ports
    exact portsSpec hg hn (tailSpec ha) (prepend hl hb) (incr hl)
  · descent_side_ports
    exact portsSpec hg hn (prepend (incr hl) (tailSpec ha)) hb (incr (incr hl))
  descent_close_ports
  unfold runBody at hx hy
  rw [runBody,Source.fold]
  simp only [tailNs,Source.share,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec (bindSpec hx) (bindSpec (feedSpec (bindSpec hy)
      (feedSpec (frontPSpec g (incr hl) ha) (slotAt g z (l+1) l 0 (by omega)))))

theorem emitImpR (I : Compiled g c p) {l r : List Fm} {b : Fm}
    (valid : infer c p = some ⟨l,b::r⟩) :
    Compiled g c (.impR p) := by
  descent_unary_row 13 using (I N (l::L) ((l+1)::R.tail) (l+2))
  · descent_open_ports
    exact portsSpec hg hn (prepend hl ha) (prepend (incr hl) (tailSpec hb)) (incr (incr hl))
  descent_close_ports
  have hr := frontPSpec g hl hb
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [tailNs,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec hr (bindSpec (feedSpec (rightStable g valid hp (l+1)) (bindSpec hx)))

theorem emitAndL1 (I : Compiled g c p) :
    Compiled g c (.andL1 a p) := by
  descent_unary_row 14 using (I N (l::L.tail) R (l+2))
  · descent_open_ports
    exact portsSpec hg hn (prepend hl (tailSpec ha)) hb (incr (incr hl))
  descent_close_ports
  have hf := frontPSpec g hl ha
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [tailNs,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec hf (bindSpec (bindSpec hx))

theorem emitAndL2 (I : Compiled g c p) :
    Compiled g c (.andL2 a p) := by
  descent_unary_row 15 using (I N ((l+1)::L.tail) R (l+2))
  · descent_open_ports
    exact portsSpec hg hn (prepend (incr hl) (tailSpec ha)) hb (incr (incr hl))
  descent_close_ports
  have hf := frontPSpec g hl ha
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [tailNs,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec hf (bindSpec (bindSpec hx))

theorem emitAndR (I : Compiled g c p) (J : Compiled g c q) :
    Compiled g c (.andR p q) := by
  descent_binary_row 16 [(I N L ((l+1)::R.tail) (l+2)), (J N L ((l+2)::R.tail) (l+3))]
  · descent_open_ports
    exact portsSpec hg hn ha (prepend (incr hl) (tailSpec hb)) (incr (incr hl))
  · descent_side_ports
    exact portsSpec hg hn ha (prepend (incr (incr hl)) (tailSpec hb)) (incr (incr (incr hl)))
  descent_close_ports
  have hr := frontPSpec g hl hb
  unfold runBody at hx hy
  rw [runBody,Source.fold]
  simp only [tailNs,Source.share,Source.twice,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec hr (bindSpec (feedSpec (bindSpec hx) (bindSpec (feedSpec (bindSpec hy)
      (bindSpec (feedSpec (feedSpec (slotAt g z (l+3) l 2 (by omega))
        (slotAt g z (l+3) (l+1) 1 (by omega))) (slotAt g z (l+3) (l+2) 0 (by omega))))))))

theorem emitOrL (I : Compiled g c p) (J : Compiled g c q) :
    Compiled g c (.orL p q) := by
  descent_binary_row 17 [(I N (l::L.tail) R (l+1)), (J N (l::L.tail) R (l+1))]
  · descent_open_ports
    exact portsSpec hg hn (prepend hl (tailSpec ha)) hb (incr hl)
  · descent_side_ports
    exact portsSpec hg hn (prepend hl (tailSpec ha)) hb (incr hl)
  descent_close_ports
  have hf := frontPSpec g hl ha
  unfold runBody at hx hy
  rw [runBody,Source.fold]
  simp only [tailNs,Source.twice,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec (feedSpec hf (bindSpec hx)) (bindSpec hy)

theorem emitOrR1 (I : Compiled g c p) :
    Compiled g c (.orR1 a p) := by
  descent_unary_row 18 using (I N L (l::R.tail) (l+2))
  · descent_open_ports
    exact portsSpec hg hn ha (prepend hl (tailSpec hb)) (incr (incr hl))
  descent_close_ports
  have hr := frontPSpec g hl hb
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [tailNs,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec hr (bindSpec (bindSpec hx))

theorem emitOrR2 (I : Compiled g c p) :
    Compiled g c (.orR2 a p) := by
  descent_unary_row 19 using (I N L ((l+1)::R.tail) (l+2))
  · descent_open_ports
    exact portsSpec hg hn ha (prepend (incr hl) (tailSpec hb)) (incr (incr hl))
  descent_close_ports
  have hr := frontPSpec g hl hb
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [tailNs,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec hr (bindSpec (bindSpec hx))

#print axioms emitOrR2

end Aperture.Graded.PrimitiveDescent.Walk