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

theorem emitId :
    Compiled g c (.id a) := by
  descent_leaf_row 1
  descent_close_ports
  have hf := frontPSpec g hl ha
  have hr := frontPSpec g hl hb
  rw [runBody,Source.fold]
  simp only [attach]
  exact feedSpec hr hf

theorem emitBotL :
    Compiled g c (.botL) := by
  descent_leaf_row 2
  descent_close_ports
  have hf := frontPSpec g hl ha
  rw [runBody,Source.fold]
  simp only [attach]
  exact hf

theorem emitWkL (I : Compiled g c p) :
    Compiled g c (.wkL a p) := by
  descent_unary_row 3 using (I N L.tail R l)
  · descent_open_ports
    exact portsSpec hg hn (tailSpec ha) hb hl
  descent_close
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [tailNs]
  simp only [attach]
  exact hx

theorem emitWkR (I : Compiled g c p) :
    Compiled g c (.wkR a p) := by
  descent_unary_row 4 using (I N L R.tail l)
  · descent_open_ports
    exact portsSpec hg hn ha (tailSpec hb) hl
  descent_close
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [tailNs]
  simp only [attach]
  exact hx

theorem emitCtrL (I : Compiled g c p) :
    Compiled g c (.ctrL p) := by
  descent_unary_row 5 using (I N (ref L 0::L) R l)
  · descent_open_ports
    exact portsSpec hg hn (prepend (firstPSpec ha) ha) hb hl
  descent_close
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [headNs]
  simp only [attach]
  exact hx

theorem emitCtrR (I : Compiled g c p) :
    Compiled g c (.ctrR p) := by
  descent_unary_row 6 using (I N L (ref R 0::R) l)
  · descent_open_ports
    exact portsSpec hg hn ha (prepend (firstPSpec hb) hb) hl
  descent_close
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [headNs]
  simp only [attach]
  exact hx

theorem emitUnfocusL (I : Compiled g c p) :
    Compiled g c (.unfocusL i p) := by
  descent_unary_row 7 using (I N (move L i) R l)
  · descent_open_ports
    exact portsSpec hg hn (focusPSpec hd ha) hb hl
  descent_close
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [moveFocus]
  simp only [attach]
  exact hx

theorem emitUnfocusR (I : Compiled g c p) :
    Compiled g c (.unfocusR i p) := by
  descent_unary_row 8 using (I N L (move R i) l)
  · descent_open_ports
    exact portsSpec hg hn ha (focusPSpec hd hb) hl
  descent_close
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [moveFocus]
  simp only [attach]
  exact hx

theorem emitCut (I : Compiled g c p) (J : Compiled g c q) :
    Compiled g c (.cut a p q) := by
  descent_binary_row 9 [(I N L (l::R) (l+1)), (J N (l::L) R (l+1))]
  · descent_open_ports
    exact portsSpec hg hn ha (prepend hl hb) (incr hl)
  · descent_side_ports
    exact portsSpec hg hn (prepend hl ha) hb (incr hl)
  descent_close
  unfold runBody at hx hy
  rw [runBody,Source.fold]
  simp only [Source.share,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec (bindSpec hx) (bindSpec hy)

theorem emitNegL (I : Compiled g c p) :
    Compiled g c (.negL p) := by
  descent_unary_row 10 using (I N L.tail (ref L 0::R) l)
  · descent_open_ports
    exact portsSpec hg hn (tailSpec ha) (prepend (firstPSpec ha) hb) hl
  descent_close
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [tailNs,headNs]
  simp only [attach]
  exact hx

#print axioms emitNegL

end Aperture.Graded.PrimitiveDescent.Walk