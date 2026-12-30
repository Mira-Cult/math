import OriginalSeedRecoder.Transport.ZeroLifts

/-! Substitution commutes with opening a binder, in every PRA model.
Variables and empty inputs do not require an external normality hypothesis. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (leOrLt)
variable {M : Type} [Ops M] [Model M]

theorem lt_drop {i j : M} (h : i <ₚ j) : i ≤ₚ P j := by
  apply lePred
  have q : j ≠ Z := by intro z;rw [z] at h;exact noSuccZ _ h
  rw [pos q];exact h

theorem le_drop {i j : M} (h : i ≤ₚ j) (q : i ≠ Z) : P i <ₚ j := by
  unfold LTh
  rw [pos q];exact h

namespace Printer
variable (p : Printer)

theorem exchangeVar (j i d a b : M) :
    p.plug (p.replace j i b) (i ⊕ₚ d) a =
    p.plug (p.replace j (S (i ⊕ₚ d)) a) i (p.plug b d a) := by
  have ij := leParts i d
  have inst : i <ₚ S (i ⊕ₚ d) := leSucc ij
  rcases leOrLt i j with g|g
  · rcases ltOrEq g with h|h
    · have nz : j ≠ Z := by intro z;rw [z] at h;exact noSuccZ _ h
      rw [substHigh _ h,plugV]
      rcases leOrLt (S (i ⊕ₚ d)) j with t|t
      · rcases ltOrEq t with u|u
        · have lo : i <ₚ P j := leTrans inst (lt_drop u)
          rw [substHigh _ (lt_drop u),substHigh _ u,plugV,substHigh _ lo]
        · rw [←u,predS,substEq,substEq,
            cancelAt p a i Z (i ⊕ₚ d) _ (leZ _) (by rw [addZero];exact ij)]
      · rw [substLow _ (le_drop (lePred t) nz),substLow _ t,plugV,substHigh _ h]
    · rw [←h,substEq,substLow _ inst,plugV,substEq,addComm,crossAt _ _ _ _ _ _ (leZ _)]
  · rw [substLow _ g,plugV,substLow _ (leTrans g ij),
      substLow _ (leTrans g (leTrans ij (leStep _))),plugV,substLow _ g]

theorem exchange (x i d a b : M) :
    p.plug (p.plug x i b) (i ⊕ₚ d) a =
    p.plug (p.plug x (S (i ⊕ₚ d)) a) i (p.plug b d a) := by
  let prop := fun (x i _ c b : M) =>
    p.plug (p.plug x i b) (i ⊕ₚ F c) (G c) =
    p.plug (p.plug x (S (i ⊕ₚ F c)) (G c)) i (p.plug b (F c) (G c))
  have result : prop x i Z (pairN d a) b := by
    refine byFour prop ?_ ?_ ?_ ?_ x i Z (pairN d a) b
    · unfold prop plug act;cert_matrix
    · intro i k c b;unfold prop;rw [plugZ,plugZ,plugZ,plugZ]
    · intro t l r i k c b v;unfold prop;rw [plugAt _ v,plugAt _ v];apply exchangeVar
    · intro t l r i k c b h il ir
      unfold prop at *
      rw [plugNode _ h,plugSmart _ h,plugNode _ h,plugSmart _ h,adv_suc,adv_add,il,ir]
  simpa only [prop,fstPair,sndPair] using result

theorem openExchange (x d a b : M) :
    p.plug (p.plug x Z b) d a =
    p.plug (p.plug x (S d) a) Z (p.plug b d a) := by
  simpa only [addZero] using p.exchange x Z d a b

#print axioms exchange
end Printer
end Aperture.PRA.Finite.Expr
