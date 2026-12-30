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

theorem emitAllL (I : Compiled g c p) :
    Compiled g c (.allL s a t p) := by
  descent_unary_row 20 using (I N (l::L.tail) R (l+1))
  · descent_open_ports
    exact portsSpec hg hn (prepend hl (tailSpec ha)) hb (incr hl)
  descent_close_ports
  have hf := frontPSpec g hl ha
  have ht : unary (left D) z = s.level := by simp only [clock_code,hd]
  have hA : unary (left (right D)) z = form a := by simp only [clock_code,hd]
  have hw : unary (right (right D)) z = term t := by simp only [clock_code,hd]
  have hm := markWSpec hg ht (Aperture.Code.constEq 0 z) hA
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [tailNs,Source.share,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec (bindSpec hx) (applySpec (p:=Source.front (liftNs g L)) hg hn hl hw hf hm)

theorem emitAllR (I : Compiled g (c.push s) p) :
    Compiled g c (.allR s a r p) := by
  descent_unary_row 21 using (I (raiseNs s l N) L (raiseL s l::R.tail) (raiseL s l+1))
  · descent_open_ports
    have ht : unary (left D) z = s.level := by simp only [clock_code,hd]
    exact portsSpec hg (newNSpec ht hl hn) ha (prepend (newLSpec ht hl) (tailSpec hb)) (incr (newLSpec ht hl))
  descent_close_ports
  have hr := frontPSpec g hl hb
  have hA : unary (left (right D)) z = form a := by simp only [clock_code,hd]
  rw [expandAllR]
  simp only [attach]
  exact feedSpec hr (bindSpec (feedSpec (stabSpec g hA (raiseL s l)) (bindSpec hx)))

theorem emitExR (I : Compiled g c p) :
    Compiled g c (.exR s a t p) := by
  descent_unary_row 22 using (I N L ((l+1)::R.tail) (l+2))
  · descent_open_ports
    exact portsSpec hg hn ha (prepend (incr hl) (tailSpec hb)) (incr (incr hl))
  descent_close_ports
  have hr := frontPSpec g hl hb
  have ht : unary (left D) z = s.level := by simp only [clock_code,hd]
  have hA : unary (left (right D)) z = form a := by simp only [clock_code,hd]
  have hw : unary (right (right D)) z = term t := by simp only [clock_code,hd]
  have hm := markWSpec hg ht (Aperture.Code.constEq 0 z) hA
  unfold runBody at hx
  rw [runBody,Source.fold]
  simp only [tailNs,Source.share,Source.app,Source.lam,pushNs]
  simp only [attach]
  exact feedSpec hr (bindSpec (feedSpec (bindSpec hx)
      (applySpec (p:=Source.slot l) hg hn (incr hl) hw (slotAt g z (l+1) l 0 (by omega))
        (notWSpec hm))))

theorem emitExL (I : Compiled g (c.push s) p) :
    Compiled g c (.exL s a r p) := by
  descent_unary_row 23 using (I (raiseNs s l N) (raiseL s l::L.tail) R (raiseL s l+1))
  · descent_open_ports
    have ht : unary (left D) z = s.level := by simp only [clock_code,hd]
    exact portsSpec hg (newNSpec ht hl hn) (prepend (newLSpec ht hl) (tailSpec ha)) hb (incr (newLSpec ht hl))
  descent_close_ports
  have hf := frontPSpec g hl ha
  rw [expandExL]
  simp only [attach]
  exact feedSpec hf (bindSpec (bindSpec hx))

#print axioms emitExL

end Aperture.Graded.PrimitiveDescent.Walk