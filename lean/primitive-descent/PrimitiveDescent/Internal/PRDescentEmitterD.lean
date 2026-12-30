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

theorem emitComp :
    Compiled g c (.comp s a) := by
  descent_leaf_row 24
  descent_close_ports
  have hr := frontPSpec g hl hb
  have ht : unary (left D) z = s.level := by simp only [clock_code,hd]
  have hA : unary (right D) z = form a := by simp only [clock_code,hd]
  rw [runBody,Source.fold]
  simp only [attach]
  exact feedSpec hr (compreSpec hg ht hA hn hl)

theorem emitExt :
    Compiled g c (.ext s) := by
  descent_leaf_row 25
  descent_close_ports
  have hr := frontPSpec g hl hb
  rw [runBody,Source.fold]
  simp only [attach]
  exact feedSpec hr (extPSpec g s z l)

theorem emitInd :
    Compiled g c (.ind a) := by
  descent_leaf_row 26
  descent_close_ports
  have hr := frontPSpec g hl hb
  rw [runBody,Source.fold]
  simp only [attach]
  exact feedSpec hr (indPSpec hg l)

theorem emitEqRefl :
    Compiled g c (.eqRefl s t) := by
  descent_leaf_row 27
  descent_close_ports
  have hr := frontPSpec g hl hb
  have ht : unary (left D) z = s.level := by simp only [clock_code,hd]
  rw [runBody,Source.fold]
  simp only [attach]
  exact feedSpec hr (reflSpec g ht hl)

theorem emitEqSubst :
    Compiled g c (.eqSubst s t u a) := by
  descent_leaf_row 28
  descent_close_ports
  have hr := frontPSpec g hl hb
  have ht : unary (left D) z = s.level := by simp only [clock_code,hd]
  have hA : unary (right (right (right D))) z = form a := by simp only [clock_code,hd]
  rw [runBody,Source.fold]
  simp only [front,fetch]
  rw [front] at hr
  simp only [attach]
  exact feedSpec hr (substSpec hg ht hA hn hl (firstPSpec ha) (atSpec ha (Aperture.Code.constEq 1 z)))

theorem emitPa :
    Compiled g c (.pa x) := by
  descent_leaf_row 29
  descent_close_ports
  have hr := frontPSpec g hl hb
  rw [runBody,Source.fold]
  simp only [attach]
  exact feedSpec hr (arithPSpec g hl hd)

#print axioms emitPa

end Aperture.Graded.PrimitiveDescent.Walk