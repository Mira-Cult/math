import StockSponsorPRADelayedLineWeakening

/-!
**Search terms** · induction anchor | recursive numeral delivery | ordered clauses | inherited induction frames
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.Code (one two pair)
open Aperture.PRA
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000


open Static (Rep)
open Static.Numerals (Gauge)
open RichGentzen (Br E Line)
variable {a b c d e : M → M}

variable {P Q : M → Prop} {D n : M}

open NumberRank (runc)
variable {p t v H T : M}
noncomputable section

def oldLeft (t p H : M) :=
  let A := oldAt p (fieldM t 2) H
  pairN (start p (G (startAt p A))) (endTree p eZeroM)
def oldRight (t p H : M) :=
  let A := oldAt p (fieldM t 2) H
  let a := indAt p A
  pairN (advance p a (G (stepAt p A))) (endTree p (eSuccM a))
def succJob (t p H : M) :=
  advance p (fieldM (fieldM t 2) 1) (G (result (work (fieldM t 2) p H)))

def Requests (D n : M) (P Q : M → Prop) (k t p H T : M) :=
  let ask := Ticket D n P Q k
  let a := fieldM t 2
  let b := fieldM t 3
  ask (oldLeft t p H) ∧ ask (oldRight t p H) ∧ ask (pairN (start p H) T) ∧
  ask (pairN (work a p H) (complete (result (succJob t p H)) T)) ∧
  ask (pairN (succJob t p H) T) ∧
  ask (pairN (work b (layer 1 a p) H) T) ∧ ask (pairN (work b (layer 2 a p) H) T)

theorem Setup.old (u : Setup D n P Q) (t p H T : M) (g : Q p) (root : Roots D n H)
    (pend : Pending p H)
    (tag : fieldM t 0 = lit 0) (same : Support D (fieldM t 2) (fieldM t 1) (fieldM t 3))
    (safe : Numeric.Safe Z (fieldM t 1))
    (mem : memM (sPosM (Numeric.isNat (fieldM t 2))) D = O)
    (l : Ticket D n P Q (runc (load p) t) (oldLeft t p H))
    (r : Ticket D n P Q (runc (load p) t) (oldRight t p H)) :
    Delivers H (view p (fieldM t 1)) (result (work t p H)) T := by
  rw [oldLeft,ticket] at l
  rw [oldRight,ticket] at r
  rw [result_old _ _ _ tag,linkedPart]
  obtain ⟨head,clean⟩ := u.clean g
  have hw : Numeric.Safe Z (top p) := by rw [head]; exact Numeric.safe_p ..
  have main := root.2.1
  rw [← head] at main
  let A := oldAt p (fieldM t 2) H
  have f := start_frame p A Z hw clean
  have s := step_frame p A Z hw clean
  have keep : Keeps H A := old_keep ..
  have lt := NumberRank.run_start_step (load p) t
  have anchor : Numeric.Safe Z (fieldM t 2) := same.elim (fun e => e.symm ▸ safe) And.left
  have base := fun U => oldPart_ok p _ _ _ _ U hw clean (ShiftMode.stable anchor) main (root.1.mem mem)
    (l.starting lt g (root.keep (keep.trans f.1)) (pend.keep (keep.trans f.1)))
    (r.advancing lt g (root.keep (keep.trans s.1)) (Numeric.safe_p ..) s.2.1)
  split
  · rename_i e
    rw [← e]
    exact base T
  rename_i ne
  obtain ⟨_,check,ends⟩ := same.resolve_left ne
  have retain := root.1.trans (base T).1
  exact u.join g root anchor safe ⟨Covariance.line_weaken retain _ check,ends⟩ (base _)

theorem Setup.working (u : Setup D n P Q) (t p H T : M)
    (calls : Requests D n P Q (runc (load p) t) t p H T) : Work D n P Q t p H T := by
  intro h g root pend
  obtain ⟨nz,safe,row⟩ := (u.terms t).mp h
  obtain ⟨l,r,z,s,v,a,b⟩ := calls
  have lt := NumberRank.run_start_step (load p) t
  rcases row with ⟨tag,same,mem⟩|⟨tag,e⟩|⟨tag,e,left⟩|⟨tag,e,left,right⟩|⟨tag,e,left,right⟩
  · exact u.old _ _ _ _ g root pend tag same safe mem l r
  · rw [result_zero _ _ _ tag,e]
    exact (ticket.mp z).starting lt g root pend
  · rw [result_succ _ _ _ tag,e]
    have child := (ticket.mp s).working (below_succ _ _ nz) left g root pend
    rw [succJob] at v
    exact stitch child ((ticket.mp v).advancing lt g (root.keep child.1)
      (u.terms.safe left) child.2.1)
  · rw [result_add _ _ _ tag,e,← view_plus]
    exact (ticket.mp a).working (by rw [plusLoad]; exact below_add _ _ nz)
      right (u.gauges.plus g left) root ((pending_layer _ _ _ _ (by decide) (by decide)).mpr pend)
  rw [result_mul _ _ _ tag,e,← view_times]
  exact (ticket.mp b).working (by rw [timesLoad]; exact below_mul _ _ nz)
    right (u.gauges.times g left) root ((pending_layer _ _ _ _ (by decide) (by decide)).mpr pend)

#print axioms Setup.old
#print axioms Setup.working
end
end StockSponsor.PRA.Delayed.Linked
