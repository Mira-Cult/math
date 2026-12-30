import StockSponsorPRADelayedExtDiagonalMoves

/-! Exact fields retained by historical Link transformations. In
particular `there` is not a fresh READ: it stores chain(flip q,q).
This module proves label transport only, not a proof of the new roof. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtDiagonalLink
open Aperture.PRA
open StockSponsor.Static (Rep)
open StockSponsor.Static.Relate (D Link)
open RichGentzen (E Br)
open ExtDiagonalMoves (flipWord bothWord)
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {a b : X → E} {d : X → D}
variable {rev : X → Bool} {C : X → Br} {v : X → Link}

def linkM (a b d rev C : M) : M := pairN a (pairN b (pairN d (pairN rev C)))
def descriptor (v : M) : M := F (G (G v))

theorem q (v : Rep u v) (z : M) :
    at1 v.Link_q.out.pr z = descriptor (at1 v.out.pr z) := by
  change at1 v.fieldsLink.second.second.first.out.pr z = _
  rw [Rep_first_M v.fieldsLink.second.second,Rep_second_M v.fieldsLink.second,
    Rep_second_M v.fieldsLink]
  rfl

theorem flip (d : Rep u d) (z : M) :
    at1 d.D_flip.out.pr z = flipWord (at1 d.out.pr z) :=
  args1_M 5 d.out z

theorem both (d : Rep u d) (z : M) :
    at1 d.D_both.out.pr z = bothWord (at1 d.out.pr z) := by
  change at1 (d.D_flip.D_chain d).out.pr z = _
  change at1 (StockSponsor.Static.args2 6 d.D_flip.out d.out).pr z = _
  rw [args2_M,flip,bothWord]

theorem mk (ha : Rep u a) (hb : Rep u b) (hd : Rep u d)
    (hr : Rep u rev) (hC : Rep u C) (z : M) :
    at1 (ha.Link_mk hb hd hr hC).out.pr z =
      linkM (at1 ha.out.pr z) (at1 hb.out.pr z) (at1 hd.out.pr z)
        (at1 hr.out.pr z) (at1 hC.out.pr z) := by
  unfold StockSponsor.Static.Rep.Link_mk
  rw [Rep_pair_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,linkM]

private theorem descriptor_link (a b d r C : M) : descriptor (linkM a b d r C) = d := by
  rw [descriptor,linkM,sndPair,sndPair,fstPair]

theorem old (p : Rep u v) (C : Rep u C) (z : M) :
    at1 (p.Link_old C).Link_q.out.pr z = at1 p.Link_q.out.pr z := by
  rw [q]
  change descriptor (at1 (p.Link_a.Link_mk p.Link_b p.Link_q p.Link_rev C).out.pr z) = _
  rw [mk,descriptor_link]

theorem swap (p : Rep u v) (z : M) :
    at1 p.Link_swap.Link_q.out.pr z = flipWord (at1 p.Link_q.out.pr z) := by
  rw [q]
  change descriptor (at1 (p.Link_b.Link_mk p.Link_a p.Link_q.D_flip p.Link_rev.not p.Link_roof).out.pr z) = _
  rw [mk,descriptor_link,flip]

theorem there (p : Rep u v) (C : Rep u C) (z : M) :
    at1 (p.Link_there C).Link_q.out.pr z = bothWord (at1 p.Link_q.out.pr z) := by
  rw [q]
  change descriptor (at1 (p.Link_b.Link_mk p.Link_b p.Link_q.D_both p.Link_rev C).out.pr z) = _
  rw [mk,descriptor_link,both]

#print axioms old
#print axioms swap
#print axioms there
end StockSponsor.PRA.Delayed.ExtDiagonalLink
