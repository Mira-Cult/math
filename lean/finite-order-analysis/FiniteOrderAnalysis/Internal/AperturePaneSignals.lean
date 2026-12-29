import FiniteOrderAnalysis.Internal.AperturePaneRegisters

/-! Graph witnesses for all twelve tests, notably the full dynamic
transport and the dynamic wire (including its current input). -/
namespace Aperture.Names.Mixed.Numerics.Pane.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.BasalColours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical
open Aperture.Names.Mixed.Numerics.BasalColours (val model val_eq val_raw val_zero val_s colour)
open Aperture.Names.Mixed.Glazed

def guardProgram (r : Bool) : PR 1 :=
  let q : Code.E := .proj 0
  Graded.Code.makeGuard (Code.left q) (Code.left (Code.right q))
    (Code.constant (Code.bit r)) (Code.right (Code.right q))

theorem guardRun (r : Bool) (h m f : Q B) :
    one (guardProgram r) (encode h (encode m f)) = guarded h m r f := by
  simp only [guardProgram,ap_makeGuard,ap_left,ap_right,ap_const,evProj1,first_pair,
    second_pair,guarded,bit]

variable {M : Henkin (vmax+3)} {U : NumTm → NumTm → Prop} {d : NumTm}

theorem visibleGuard (r : Bool) :
    Quad M (fun h m f w => Equal M ((data M d).guard h m r f) w) := by
  intro Y a h m f w _ uh um uf uw
  have t := Term.one (guardProgram r)
    ((Term.atom (B := BasalColours.model M) uh).encode ((Term.atom um).encode (Term.atom uf)))
  refine (same t (Term.atom uw)).iffOf fun y => ?_
  change one (guardProgram r) (encode (BasalColours.val M (h y)) (encode (BasalColours.val M (m y))
    (BasalColours.val M (f y)))) = BasalColours.val M (w y) ↔ Equal M ((data M d).guard (h y) (m y) r (f y)) (w y)
  rw [guardRun,← BasalColours.val_eq]
  change _ ↔ BasalColours.val M (raw (guarded _ _ _ _)) = _
  rw [BasalColours.val_raw]

theorem visibleWire (t : Glazed.Binary M U) (r : Bool) :
    Quad M (fun h z => Done (ops M U) (.wire h z r)) := by
  intro Y a h z f l p uh uz uf ul
  exact seenRun t p uf (seenPut p 7
    ((Term.atom uh).encode ((Term.atom uz).encode (Term.fixed p (bit (BasalColours.model M) r)))) (Term.atom ul))

theorem visible (t : Glazed.Binary M U) : Glazed.Visible M (ops M U) (data M d) where
  atoms := by
    intro c Y a f i u p s v w
    exact seenRead c p (Term.atom (B := BasalColours.model M) s) (Term.atom v) (Term.atom w)
  pool := by
    intro Y a l y _ x z
    exact seenPool (Term.atom (B := BasalColours.model M) x) (Term.atom z)
  run := t
  call := by
    intro Y a f x k p u v w
    exact seenRun t p v (seenPut p 3 (Term.atom u) (Term.atom w))
  opening := by
    intro Y a x k p v w
    exact seenRun t p v (seenPut p 4 (Term.fixed p 0) (Term.atom w))
  loop := by
    intro Y a n f x k p s u v w
    exact seenRun t p v (seenPut p 8 ((Term.atom s).encode (Term.atom u)) (Term.atom w))
  build := by
    intro Y a n l x k p s u v w
    exact seenRun t p v (seenPut p 1 ((Term.atom s).encode (Term.atom u)) (Term.atom w))
  endM := by
    intro Y a u p x
    exact same (Term.atom (B := BasalColours.model M) x).first.first (Term.fixed p _)
  gate := by
    intro Y a u f p x y
    exact (same (Term.atom (B := BasalColours.model M) x).first.first (Term.fixed p _)).conj
      (same (Term.atom (B := BasalColours.model M) x).first.second (Term.atom y))
  ask := by
    intro Y a f x k p u v w
    exact seenRun t p v (seenPut p 10 (Term.atom u) (Term.atom w))

  guard := visibleGuard (d := d)
  wire := visibleWire t

end
end Aperture.Names.Mixed.Numerics.Pane.Machine
