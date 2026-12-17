import GentzenSocketLiveOn

/-! All levels, one ordered end-sequent, one advertised reserve, one clock run. Quantification over reply streams is in LiveOn, including at interior checkpoints. -/
namespace Gentzen.Reducer.Mix.Meter
open Z3Source
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
set_option pp.proofs false

open Aperture Aperture.Graded Aperture.Graded.Raw Aperture.Tier.Source
open Gentzen.Socket.Raw (Room)
open Gentzen.Reducer.Payment
variable {k n m j : Nat} {i : Target.Input k}
variable {r s t : Payment.Slot i} {xs ys zs : List Event}

open Gentzen.Reducer.Mix.Output (Stamp push exec emit lines)
variable {program : Body (Payment.band i) (Payment.width i)}
  {A B C : List Pf} {as bs : List Stamp}

theorem settle {w : Bill} {out : Pf}
    (start : Cursor i program n n Graded.start [])
    (ok : infer (Ctx.empty k) out = some (Payment.Claim i))
    (norm : Relative out) (small : w.charge + lines out ≤ n) :
    Settlement i program n out w := by
  have eq : cost w.word = w.charge := Bill.price _
  obtain ⟨r,xs,h,l,t⟩ := pay (as:=w.word) start (by omega)
  rw [eq] at l t
  have rem : (emit out).length ≤ n-w.charge := by rw [Output.emitLength];omega
  obtain ⟨s,ys,u,ly,v⟩ := assemble t rem (Output.literal out [])
  rw [Output.emitLength] at ly v
  refine ⟨ok,norm,small,start.live,r,s,xs,ys,⟨h,l,?_⟩,⟨u,ly,?_⟩,v.live⟩
  · intro a b e
    rw [e] at h
    obtain ⟨r',vs,ws,z,f,c,g⟩ := h.split
    rw [List.nil_append] at c g
    exact ⟨r',vs,ws,z,f,c.live,g⟩
  · intro a b e
    rw [e] at u
    obtain ⟨B,r',vs,ws,z,st,f,c,g⟩ := u.typedSplit ok
    exact ⟨B,r',vs,ws,z,st,f,c.live,g⟩

/-
Release scope: `Target.Input k` is a checked closed canonical well-ordering
input at a fixed finite ceiling, not an arbitrary sequent. `small` bounds
the input's structural size. The displayed inequalities bound the padded
launch dimensions. `Settlement` accounts for the selected operation bill
and stock print of the staged output at the same claim.
`Relative` does not ban prescribed theory-supplier cuts from that print.
This does not export an all-Stock source-guided local reducer or an
object-PRA proof of Gentzen normalization.
-/
theorem consolidated (i : Target.Input k) {n : Nat} (small : sizeOf i.proof ≤ n) :
    let y := staged i.checked
    let p := tiny i n
    p.p.nodes ≤ (Payment.original i).p.nodes + 3720 + 112*n.log2 ∧
    p.n ≤ max (Payment.original i).n (53 + 16*n.log2) + 1 ∧
    Settlement i p (Aperture.Code.unary Numeric.universal n) y.out.code y.receipt := by
  intro y p
  obtain ⟨u,v⟩ := dimensions i n
  obtain ⟨ok,norm,z⟩ := Output.whole small i.checked
  exact ⟨u,v,settle (startup i n) ok norm z⟩

end Gentzen.Reducer.Mix.Meter

#print axioms Gentzen.Reducer.Mix.Meter.settle
#print axioms Gentzen.Reducer.Mix.Meter.consolidated
