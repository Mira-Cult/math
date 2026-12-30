import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStableConnect

/-! Stability of every numerical source formula in every arithmetic
    model. `stableT` proves the printer’s literal code with its own
    primitive-recursive certificate, not a choice of hidden annotations. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
namespace Stable
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t : M}


theorem root (t a v d D g e : M)
    (ih : F (pairN t a) ≠ Z → read Promise (next (pairN t a) v d D g e)) :
    Promise (pairN t a) v d D g e := by
  rintro ⟨n,m,k⟩
  rw [compute,assemble]
  simp only [next,fstPair,sndPair,readPack] at ih
  rcases fmCases t with h | h | ⟨l,r⟩ | ⟨l,r⟩
  · rw [interpLeaf h] at k
    rw [Exec.small h,descLeaf h,interpLeaf h]
    exact leafT n k
  · subst t
    rw [interpNeg] at k
    rw [Exec.large (leR _),eqvHit _ _ rfl,descNeg,dneg,sndPair,interpNeg]
    exact negT n.1 (vInterp ..) k
  · have p : lit 3 ≤ₚ t := leTrans (leStep _) l
    have b : t ≠ Z := (ltNe (leTrans (Exec.ltLit (show 0 < 3 by decide)) p)).symm
    rw [interpPair l r] at k
    rw [Exec.large p,eqvMiss _ _ (ltNe l).symm,Exec.small r,descPair l r,interpPair l r]
    exact pairT l r n m k (ih b)
  · have p : lit 3 ≤ₚ t := leTrans (leStep _) l
    have b : t ≠ Z := (ltNe (leTrans (Exec.ltLit (show 0 < 3 by decide)) p)).symm
    rw [interpQuant r] at k
    rw [Exec.large p,eqvMiss _ _ (ltNe l).symm,Exec.large r,descQuant r,interpQuant r]
    exact binderT r n k (ih b)

theorem every (x v d D g e : M) : Promise x v d D g e := by
  apply byPromise _ x v d D g e
  intro y v d D g e
  rw [←pair_decode y]
  exact root (F y) (G y) v d D g e

end Stable

variable {M : Type} [Ops M] [Model M]

/-- The certificate does not need the numerical grade or the caller's
    context: its variable occurrences all point to binders inside it. -/
def stabCert (_v _g e x : M) := Stable.cert e x
declare_model_quote qStabCert for stabCert [v, g, e, x]

theorem stableT {v d D g e x : M}
    (ok : Clean g) (n : View.Normal e) (k : View.depth x ⊕ₚ lit 6 ≤ₚ d) :
    Proves nativeB v d D g (stabCert v g e x) (G (descN x))
      (arr (double (interp e x)) (interp e x)) := by
  refine Stable.every x v d D g e ⟨ok,n,Stable.Room.fromAdd ?_⟩
  rw [hInterp];exact k

#print axioms stableT
#print axioms qStabCert
end Aperture.PRA.Finite.Expr.Plain
