import OriginalSeedRecoder.Transport.OmegaRename
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

/-! Commutation of raising with substitution; needed when an arrow
copies an already checked wire beneath a numerical binder. -/

namespace Rename
open Expr.Printer

theorem crossVar (p : Expr.Printer) (j i k a b : M) :
    p.shift (p.replace j i a) (i ⊕ₚ k) b =
      p.replace (cutoff j (S (i ⊕ₚ k)) b) i (p.shift a k b) := by
  rcases leOrLt i j with h|h
  · rcases ltOrEq h with h|rfl
    · rw [p.substHigh h,p.shiftVar]
      have e : j ≠ Z := by intro e;rw [e] at h;exact noSuccZ _ h
      rcases leOrLt (S (i ⊕ₚ k)) j with q|q
      · have z : i ⊕ₚ k ≤ₚ P j := by apply lePred;rw [pos e];exact q
        rw [shiftHigh z,shiftHigh q,p.substHigh (leTrans h (leParts _ _))]
        have r : P (j ⊕ₚ b) = P j ⊕ₚ b := by rw [←pos e,addSucc,predS,predS]
        rw [r]
      · have z : P j <ₚ i ⊕ₚ k := by unfold LTh;rw [pos e];exact lePred q
        rw [shiftLow z,shiftLow q,p.substHigh h]
    · rw [p.substEq,shiftLow (leSucc (leParts i k)),p.substEq,addComm i k,
        commute p _ _ _ _ _ (leZ _)]
  · rw [p.substLow h,p.shiftVar,shiftLow (leTrans h (leParts i k)),
      shiftLow (leTrans (leTrans h (leParts i k)) (leStep _)),p.substLow h]

theorem crossOpen (p : Expr.Printer) (x i k a b : M) :
    p.shift (p.plug x i a) (i ⊕ₚ k) b =
      p.plug (p.shift x (S (i ⊕ₚ k)) b) i (p.shift a k b) := by
  have m := byFour (fun x i _ a t =>
    p.shift (p.plug x i a) (i ⊕ₚ F t) (G t) =
      p.plug (p.shift x (S (i ⊕ₚ F t)) (G t)) i (p.shift a (F t) (G t)))
    ?_ ?_ ?_ ?_ x i Z a (pairN k b)
  simpa only [fstPair,sndPair] using m
  · unfold shift plug act;cert_matrix
  · intro i _ a t;rw [plugZ,shiftZ,shiftZ,plugZ]
  · intro t l r i _ a d v
    rw [plugAt _ v,shiftAt _ v,plugV,crossVar]
  · intro t l r i _ a d nt il ir
    rw [plugNode _ nt,shiftSmart _ nt,shiftNode _ nt,plugSmart _ nt,adv_suc,adv_add,il,ir]

end Rename

theorem shiftOpened (x b i a : M) :
    machine.shift (opened x b) i a = opened (machine.shift x (S i) a) (machine.shift b i a) := by
  simpa only [opened,addZero] using Rename.crossOpen machine x Z i b a
theorem readShift {x t : M} (h : read x t) (i a : M) :
    read (machine.shift x i a) (machine.shift t i a) := by
  rw [h.2,shiftOpened]
  conv => lhs;rw [h.1]
  rw [shiftArgs,shiftName,readArgs]

variable {d c w z r x y : M}
theorem pullShift (p : pull d c z x y) (i a : M) :
    pull d c z (machine.shift x i a) (machine.shift y i a) := by
  obtain ⟨u,v,k,e⟩ := pullIff.mp p
  rw [u,shiftTagged]
  exact pullIntro v (readShift k i a) (movingShift e i a)

theorem cardShift (k : card d w z r x y) (i a : M) :
    card d w z r (machine.shift x i a) (machine.shift y i a) := by
  refine byCard (fun D t j b s q n e => card D t j b (machine.shift s n e) (machine.shift q n e))
    ⟨cApply (fun D t j b s q n e =>
      cardN D t j b (machine.shift s n e) (machine.shift q n e)) (F sym) (G sym),
      by intro u;simp only [cApply,card,Printer.shift,Printer.act,omega_quote]⟩
      ?_ ?_ ?_ ?_ k i a
  · intro _ _ _ _ _ _ n l v;exact (cardBlank ..).mpr (movingShift v n l)
  · intro _ _ _ _ _ _ _ n l v
    rw [cardHit]
    rcases v with ⟨f,e⟩|⟨f,e⟩
    · exact .inl ⟨f,pullShift e n l⟩
    · exact .inr ⟨f,pullShift e n l⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ n u v j m l e f g
    have l1 := cardBound l
    have e1 := cardBound e
    rw [shiftArrow,shiftArrow,cardArrow,heightShift l1.1,heightShift e1.1,
      heightShift l1.2.1,heightShift e1.2.1]
    exact ⟨n,u,v,j,m,f,g⟩
  · intro _ _ _ _ _ _ _ _ _ n u j m l f
    have t := cardBound l
    rw [shiftUni,shiftUni,cardUni,heightShift t.1,heightShift t.2.1]
    exact ⟨n,u,j,m,f⟩


#print axioms Rename.crossOpen
#print axioms readShift
#print axioms cardShift
end Aperture.PRA.Finite.View
